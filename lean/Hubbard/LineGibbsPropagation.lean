module

public import Hubbard.LineFiber
public import Hubbard.LineGibbsRecursion

/-!
# Propagation between half-line differences in the infinite Gibbs space

The volume-independent recursion passes to the limit before closing the
half-line algebra. Taking the Hilbert adjoint then handles the other spatial
ordering. The resulting estimate holds at every real time.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.GibbsLR
open ExpLocality CARTrace

variable (p : Model) {X : Family}

theorem cut_quasi (hx : Local X) (i : ℤ) (t : ℝ) :
    Quasi (fun n => cut p i t (X n)) := by
  let z := Complex.I * (t:ℂ)
  obtain ⟨m, hm⟩ := hx
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)).const_mul (localBound p m X ‖z‖)
  rw [mul_zero] at ht
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, Local.conj p z (X := X) ⟨m,hm⟩ ((box (m+r)).erase i), ?_⟩
  filter_upwards [eventually_ge_atTop (m+r)] with n hn
  have hm' : m ≤ n := by omega
  have hz : ‖z‖ ≤ ‖z‖ := le_rfl
  have hh := mul_nonneg (norm_nonneg z) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hm.mem n hm')
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have h := two_sided_sub_le (u := 4) ((box n).erase i) ((box (m+r)).erase i)
    r hh (scaled_le p n hz) (scaled_far p n z) h0 h0 hnz hnz hnear (by norm_num)
    (fun j hj => by
      have hj' := abs_lt.mp hj
      simp only [Finset.mem_erase, mem_box]
      omega)
  refine le_trans ?_ hr.le
  rw [localBound, hm.norm_eq le_rfl hm', cut, ← conj_evolve]
  simpa only [z, conj, sum_scaled, add_zero, one_div] using h

theorem limit_cut {i : ℤ} (hx : Local X) (r : ℕ)
    (hm : ∀ᶠ n in atTop, X n ∈ supp n (Set.Ioi (i+r))) (t : ℝ) :
    stateNorm p (ofQuasi (cut_quasi p hx i t) - flow p t (ofQuasi hx.quasi)) ≤
      GibbsLR.amplitude p * stateNorm p (ofQuasi hx.quasi) *
        Real.exp (speed p * Real.exp 1 * |t| - r) := by
  rw [flow_ofQuasi, ← ofQuasi_sub]
  refine le_of_tendsto_of_tendsto (tendsto_stateNorm p _) (((tendsto_stateNorm p hx.quasi).const_mul
    (GibbsLR.amplitude p)).mul_const _) ?_
  filter_upwards [hm] with n hn
  simp only [Pi.sub_apply, act, conj_evolve]
  exact cut_exponential p r hn t

end Hubbard.Line.GibbsLR

namespace Hubbard.Line.GNS
open CARTrace GibbsLR
variable (p : Model) {i j : ℤ} {A : ChainAlg} {u : Space p}

theorem cut_half {X : Family} (hx : Local X)
    (hm : ∀ᶠ n in atTop, X n ∈ supp n (Set.Ioi i)) (t : ℝ) :
    ket p (ofQuasi (cut_quasi p hx i t)) ∈ half p (i+1) := by
  refine (closed_half p (i+1)).mem_of_tendsto
    ((continuous_ket p).continuousAt.tendsto.comp (cut_quasi p hx i t).tendsto_boxEmbed) ?_
  filter_upwards [hm] with n hn
  exact ket_mem_half p (boxEmbed_mem_alg (supp_mono (fun k hk => by
    rw [Set.mem_Ioi] at hk
    rw [Set.mem_Ici]
    omega) (cut_mem p hn t)))

def envelope (t : ℝ) (m : ℤ) : ℝ :=
  GibbsLR.amplitude p * Real.exp (speed p * Real.exp 1 * |t| + 1 - |(m:ℝ)|)

theorem envelope_pos (t : ℝ) (m : ℤ) : 0 < envelope p t m :=
  mul_pos (GibbsLR.amplitude_pos p) (Real.exp_pos _)

theorem forward_local (h : i < j) (ha : A ∈ alg annihilate (Set.Ici j)) (t : ℝ) :
    ‖F p i (run p t (ket p A))‖ ≤ envelope p t (i-j) * ‖ket p A‖ := by
  let r := (j-i-1).toNat
  have hA : LR.centred p A ∈ alg annihilate (Set.Ici j) :=
    sub_mem ha ((alg annihilate _).smul_mem (one_mem _) _)
  obtain ⟨X, hx, he, hm⟩ := exists_supported_local hA
  have hm' : ∀ᶠ n in atTop, X n ∈ supp n (Set.Ioi (i+r)) := by
    filter_upwards [hm] with n hn
    refine supp_mono ?_ hn
    intro k hk
    rw [Set.mem_Ici] at hk
    rw [Set.mem_Ioi]
    unfold r
    omega
  have hs : ∀ᶠ n in atTop, X n ∈ supp n (Set.Ioi i) := by
    filter_upwards [hm'] with n hn
    exact supp_mono (Set.Ioi_subset_Ioi (by omega)) hn
  have hv := F_vanish p (by omega : i < i+1) (cut_half p hx hs t)
  have hl := limit_cut p hx r hm' t
  have hb := (norm_F_le p i _).trans ((norm_ket_le_stateNorm p _).trans hl)
  rw [map_sub, map_sub, hv, zero_sub, norm_neg, ← run_ket, he, ket_centred, ← norm_ket_centred] at hb
  refine hb.trans_eq ?_
  have hr : |((i-j:ℤ):ℝ)| = (r:ℝ) + 1 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (show (i-j).natAbs = r + 1 by unfold r; omega)
  rw [envelope, hr, add_sub_add_right_eq_sub, mul_right_comm]

theorem forward (h : i < j) (hu : u ∈ half p j) (t : ℝ) :
    ‖F p i (run p t u)‖ ≤ envelope p t (i-j) * ‖u‖ := by
  refine half_induction p (C := fun v => ‖F p i (run p t v)‖ ≤ envelope p t (i-j) * ‖v‖)
    hu (isClosed_le (((F p i).continuous.comp (run p t).continuous).norm)
      (continuous_const.mul continuous_id.norm)) fun A ha => ?_
  exact forward_local p h ha t

theorem forward_block (h : i < j) (u : Space p) (t : ℝ) :
    ‖F p i (run p t (F p j u))‖ ≤ envelope p t (i-j) * ‖u‖ :=
  (forward p h (F_mem p j u) t).trans
    (mul_le_mul_of_nonneg_left (norm_F_le p j u) (envelope_pos p t _).le)

theorem adjoint_block (i j : ℤ) (u v : Space p) (t : ℝ) :
    inner ℂ (F p i (run p t (F p j u))) v = inner ℂ u (F p j (run p (-t) (F p i v))) := by
  rw [inner_F, inner_run, inner_F]

theorem backward_block (h : j < i) (u : Space p) (t : ℝ) :
    ‖F p i (run p t (F p j u))‖ ≤ envelope p t (i-j) * ‖u‖ := by
  let v := F p i (run p t (F p j u))
  by_cases hz : v = 0
  · change ‖v‖ ≤ _
    rw [hz, norm_zero]
    exact mul_nonneg (envelope_pos ..).le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have he := forward_block p h v (-t)
  rw [envelope, abs_neg, Int.cast_sub, abs_sub_comm, ← Int.cast_sub, ← envelope] at he
  have hs := (norm_inner_le_norm (𝕜 := ℂ) u _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [← adjoint_block, show F p i (run p t (F p j u)) = v from rfl,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    sq, ← mul_assoc, mul_comm ‖u‖] at hs
  exact hs

theorem one_le_envelope (t : ℝ) : 1 ≤ envelope p t 0 := by
  have hs := speed_nonneg p
  rw [envelope, Int.cast_zero, abs_zero, sub_zero]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (sq_nonneg _))
    (Real.one_le_exp_iff.mpr (by positivity))

/-- Quantitative half-line propagation, with no time cutoff. -/
theorem propagation (i j : ℤ) (u : Space p) (t : ℝ) :
    ‖F p i (run p t (F p j u))‖ ≤ envelope p t (i-j) * ‖u‖ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact forward_block p h u t
  · rw [sub_self]
    apply (norm_F_le p _ _).trans
    rw [LinearIsometry.norm_map]
    exact (norm_F_le p i _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_envelope p t))
  · exact backward_block p h u t

end Hubbard.Line.GNS

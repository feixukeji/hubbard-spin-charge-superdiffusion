module

public import Hubbard.LineSeparated
public import Hubbard.LineGreenKubo

/-!
# Real-time three-point estimate on the infinite chain

Stationarity moves the time evolution onto the one-body test observable.
Its truncation radius depends on both the separation and the translation,
so even the discarded operator-norm error has an absolutely summable tail.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace

variable (p : Model) {R : ℕ} {r : ℤ} {t : ℝ} {A B C : ChainAlg}

theorem light_cone_bandRate {m n : ℕ} (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (m:ℝ)) :
    Real.exp (8 * Real.exp 1 * |t| - 1 + -((max m n / 48 : ℕ) : ℝ)) ≤
      bandRate p ^ m * bandRate p ^ n := by
  have hd : (m:ℝ) + (n:ℝ) ≤ 2 * (max m n : ℕ) := by exact_mod_cast (by omega :
    m + n ≤ 2 * max m n)
  have hm : (m:ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
  have hs : ((max m n : ℕ):ℝ) ≤ 48 * (((max m n / 48 : ℕ):ℝ) + 1) := by
    exact_mod_cast (by omega : max m n ≤ 48 * (max m n / 48 + 1))
  rw [bandRate, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  have hc := mul_le_mul_of_nonneg_left (le_max_left (-1:ℝ) (Real.log (rate p)))
    (by positivity : 0 ≤ (m:ℝ)+n)
  linarith

theorem three_point_flow (ha : A ∈ alg annihilate (around 0 R))
    (hb : B ∈ evenAlg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0)
    (hg : 24*R+12 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ))
    (z : ℤ) :
    ‖pairAt p A (flow p t (B * translate r C)) z‖ ≤
      bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (130 * ‖A‖ * ‖B‖ * ‖C‖) := by
  let s := max r.natAbs z.natAbs / 48
  let U := LR.centred p (LR.internal p (0-R-s) (0+R+s) (-t) (star A))
  have h := (LR.flow_truncations p (by omega : (0:ℤ)-R ≤ 0+R)
    (star_mem ha) (-t)).centre p
  have hm : U ∈ alg annihilate (around 0 (R+s)) := by
    unfold around
    rw [Nat.cast_add, ← sub_sub, ← add_assoc]
    exact h.mem s
  have hn : ‖U‖ ≤ 2 * ‖A‖ := by
    simpa only [norm_star] using h.bounded s
  have he : ‖flow p (-t) (star A) - U‖ ≤ 2*‖A‖ *
      (bandRate p ^ r.natAbs * bandRate p ^ z.natAbs) := by
    have heq : LR.centred p (flow p (-t) (star A)) = flow p (-t) (star A) := by
      simp only [LR.centred,state_invariant,state_star,ha0,star_zero,zero_smul,sub_zero]
    have hh := h.error s
    rw [heq, norm_star, abs_neg, ← mul_assoc 2, mul_assoc (2 * ‖A‖), ← Real.exp_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (light_cone_bandRate p (n := z.natAbs) ht) (by positivity))
  have hb' : translate z B ∈ evenAlg annihilate (around z (R+s)) := by
    have hz := translate_even_around z hb
    rw [zero_add] at hz
    exact evenAlg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hz
  have hc' : translate (z+r) C ∈ evenAlg annihilate (around (z+r) (R+s)) := by
    have hz := translate_even_around (z+r) hc
    rw [zero_add] at hz
    exact evenAlg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hz
  have hh := three_point p hm hb' hc' (LR.state_centred ..)
    (by rw [state_translate,hb0]) (by rw [state_translate,hc0])
  rw [norm_translate,norm_translate] at hh
  have hp := bandRate_pos p
  have hq := gap_le_bandRate p (Or.inl rfl)
    (by unfold s; omega : 16*(R+s)+8 ≤ max r.natAbs z.natAbs)
  have h₁ := hh.trans (mul_le_mul hq
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
    (by positivity) (by positivity))
  have h₂ := (norm_state_apply_le p
    ((flow p (-t) (star A) - U) * (translate z B * translate (z+r) C))).trans
      (norm_mul_le_of_le he (norm_mul_le _ _))
  rw [norm_translate,norm_translate] at h₂
  rw [pairAt,chainCov,state_star,ha0,star_zero,zero_mul,sub_zero,translate_flow,
    state_move_flow,map_mul (translate z), ← translate_add_apply,add_comm r z]
  have heq (X Y Z : ChainAlg) : X * Z = (X-Y)*Z + Y*Z := by rw [sub_mul, sub_add_cancel]
  rw [heq _ U,map_add]
  exact (norm_add_le_of_le h₂ h₁).trans_eq (by ring)

theorem three_point_flow_sum (ha : A ∈ alg annihilate (around 0 R))
    (hb : B ∈ evenAlg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0)
    (hg : 24*R+12 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) :
    Summable (pairAt p A (flow p t (B * translate r C))) ∧
      (∑' z : ℤ, ‖pairAt p A (flow p t (B * translate r C)) z‖) ≤
        bandRate p ^ r.natAbs * bandMass p * (130 * ‖A‖ * ‖B‖ * ‖C‖) :=
  band_sum p (three_point_flow p ha hb hc ha0 hb0 hc0 hg ht)

theorem three_point_momentum (k : ℝ) (ha : A ∈ alg annihilate (around 0 R))
    (hb : B ∈ evenAlg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0)
    (hg : 24*R+12 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) :
    ‖momentumPair p k A (flow p t (B * translate r C))‖ ≤
      bandRate p ^ r.natAbs * bandMass p * (130 * ‖A‖ * ‖B‖ * ‖C‖) := by
  obtain ⟨hs, hh⟩ := three_point_flow_sum p ha hb hc ha0 hb0 hc0 hg ht
  refine (norm_tsum_le_tsum_norm (summable_phase_mul k hs).norm).trans ?_
  simpa only [norm_mul, norm_phase, one_mul] using hh

theorem currentOp_even_around (q : Channel) (x : ℤ) :
    currentOp q x ∈ evenAlg annihilate (around x 1) := by
  rw [currentOp_eq]
  apply current_even <;> simp only [around,Set.mem_Icc] <;> omega

theorem densityOp_even_around (q : Channel) (x : ℤ) :
    densityOp q x ∈ evenAlg annihilate (around x 1) := by
  rw [densityOp_eq]
  apply density_even
  simp only [around,Set.mem_Icc]
  omega

theorem centred_even {S : Set ℤ} (ha : A ∈ evenAlg annihilate S) :
    LR.centred p A ∈ evenAlg annihilate S :=
  sub_mem ha ((evenAlg annihilate S).smul_mem (one_mem _) _)

theorem current_current_density (k : ℝ) (q q' q'' : Channel)
    (hg : 36 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) :
    ‖momentumPair p k (currentOp q 0) (flow p t (currentOp q' 0 *
      translate r (LR.centred p (densityOp q'' 0))))‖ ≤
        bandRate p ^ r.natAbs * bandMass p * 2080 := by
  have hp := bandRate_pos p
  have hm := bandMass_pos p
  refine (three_point_momentum p k (evenAlg_le (currentOp_even_around q 0))
    (currentOp_even_around q' 0) (centred_even p (densityOp_even_around q'' 0))
    (state_currentOp ..) (state_currentOp ..) (LR.state_centred ..) hg ht).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hu := (LR.norm_centred p _).trans
    (mul_le_mul_of_nonneg_left (norm_densityOp q'' 0) (by norm_num))
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (norm_currentOp q 0)
    (by norm_num : (0:ℝ) ≤ 130)) (norm_currentOp q' 0) (norm_nonneg _) (by norm_num))
    hu (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

end Hubbard.Line
module

public import Hubbard.LineOpenChain
public import Hubbard.LineMomentumBound
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bulk and tail estimates for density covariances

The comparison constants do not depend on the two positions or the length
of the physical open interval. The error for a complete row is summable
in the displacement and goes to zero with the distance to the boundary.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (q : Channel) {L N : ℕ} {a b : ℤ}

/-- Comparison for a local family in the positive half of the box. -/
theorem bulk_expect_error {X : Family} {r : ℕ} (hx : LocalAt r X)
    (hr : r + N ≤ L) (hmem : X L ∈ supp L (Set.Icc (1 + N) (r:ℤ)))
    (hleft : 1 + N ≤ r) :
    ‖expect p L (openSites L) (X L) - omega p X‖ ≤ 12 * ‖X r‖ * rate p ^ N := by
  have h₁ : ‖expect p L (openSites L) (X L) - finite p X L‖ ≤
      4 * ‖X L‖ * rate p ^ N := by
    refine compare_inside p (by omega) hmem ?_
    intro i hi hi'
    rw [openSites, Finset.mem_Icc, mem_box]
    omega
  rw [← hx.norm_eq le_rfl (show r ≤ L by omega)] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ (finite p X L) _).trans
    ((add_le_add h₁ (hx.error p hr)).trans (le_of_eq (by ring)))

theorem bulk_density_error (ha : 1 + (N:ℤ) ≤ a) (hb : a + N ≤ L) :
    ‖expect p L (openSites L) (dens L q a) - state p (densityOp q a)‖ ≤
      24 * rate p ^ N := by
  rw [densityOp, state_ofQuasi]
  have h := bulk_expect_error p (N := N) (L := L) (densityAt_localAt q a le_rfl)
    (by omega) (dens_mem q (mem_box.mpr (by omega)) (Set.mem_Icc.mpr (by omega))) (by omega)
  have hp := rate_pos p
  exact h.trans (mul_le_mul_of_nonneg_right (by
    change 12 * ‖dens _ q a‖ ≤ 24
    linarith [norm_dens a.natAbs q a]) (by positivity))

theorem bulk_product_error (ha : 1 + (N:ℤ) ≤ a) (ha' : a + N ≤ L)
    (hb : 1 + (N:ℤ) ≤ b) (hb' : b + N ≤ L) :
    ‖expect p L (openSites L) (dens L q a * dens L q b) -
      state p (densityOp q a * densityOp q b)‖ ≤ 48 * rate p ^ N := by
  let r := max a.natAbs b.natAbs
  have h₁ := densityAt_localAt q a (show a.natAbs ≤ r from le_max_left _ _)
  have h₂ := densityAt_localAt q b (show b.natAbs ≤ r from le_max_right _ _)
  rw [densityOp, densityOp, ← ofQuasi_mul, state_ofQuasi]
  have h := bulk_expect_error p (N := N) (L := L) (h₁.mul h₂)
    (by unfold r; omega)
    (mul_mem (dens_mem q (mem_box.mpr (by omega)) (Set.mem_Icc.mpr (by unfold r; omega)))
      (dens_mem q (mem_box.mpr (by omega)) (Set.mem_Icc.mpr (by unfold r; omega))))
    (by unfold r; omega)
  have hp := rate_pos p
  have hn := norm_mul_le_of_le (norm_dens r q a) (norm_dens r q b)
  exact h.trans (mul_le_mul_of_nonneg_right (by
    change 12 * ‖dens r q a * dens r q b‖ ≤ 48
    linarith) (by positivity))

def densityPair (x : ℤ) := chainCov p (densityOp q 0) (densityOp q x)

theorem densityPair_sub (i k : ℤ) :
    chainCov p (densityOp q i) (densityOp q k) = densityPair p q (k-i) := by
  simpa only [translate_densityOp, zero_add, densityPair] using
    chainCov_translate_pair p (densityOp q 0) (densityOp q 0) i k

theorem bulk_cov_error (ha : 1 + (N:ℤ) ≤ a) (ha' : a + N ≤ L)
    (hb : 1 + (N:ℤ) ≤ b) (hb' : b + N ≤ L) :
    ‖cov p L (openSites L) (dens L q a) (dens L q b) - densityPair p q (b-a)‖ ≤
      144 * rate p ^ N := by
  have h₁ := bulk_product_error p q ha ha' hb hb'
  have h₂ := norm_mul_le_of_le (bulk_density_error p q ha ha')
    ((norm_expect_le p L (openSites L) _).trans (norm_dens L q b))
  have h₃ := norm_mul_le_of_le ((norm_state_apply_le p _).trans (norm_densityOp q a))
    (bulk_density_error p q hb hb')
  rw [← densityPair_sub, cov, chainCov]
  have e (x y a b c d : ℂ) : x - a * b - (y - c * d) =
      (x-y) - (a-c) * b - c * (b-d) := by ring
  rw [e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  exact le_of_eq (by ring)

theorem density_cov_tail (S : Finset ℤ) (ha : a ∈ box L) (hb : b ∈ box L) :
    ‖cov p L S (dens L q a) (dens L q b)‖ ≤ 8 * rate p ^ (b-a).natAbs := by
  have hp := rate_pos p
  have h : 2 * ‖dens L q a‖ * ‖dens L q b‖ ≤ 8 := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (norm_dens L q a) (by norm_num : (0:ℝ) ≤ 2))
      (norm_dens L q b) (norm_nonneg _) (by norm_num)).trans
    norm_num
  rw [mul_comm (8:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rcases le_total a b with h | h
  · exact cluster p (a := a) S (dens_mem q ha (by simp))
      (dens_mem q hb (Set.mem_Ioi.mpr (by omega)))
  · exact cluster_rev p (a := b) S (dens_mem q ha (Set.mem_Ioi.mpr (by omega)))
      (dens_mem q hb (by simp))

theorem densityPair_bound (x : ℤ) :
    ‖densityPair p q x‖ ≤ 8 * rate p ^ x.natAbs := by
  refine le_of_tendsto (tendsto_chainCov p (densityAt_local q 0).quasi
    (densityAt_local q x).quasi).norm ?_
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  simpa only [sub_zero, densityAt] using! density_cov_tail p q (box n) (zero_mem_box n)
    (box_mono hn (mem_box_natAbs x))

/-- The finite row is extended by zero beyond either end. -/
def rowEntry (i : Fin L) (x : ℤ) : ℂ :=
  if openPos i + x ∈ openSites L then
    cov p L (openSites L) (dens L q (openPos i)) (dens L q (openPos i + x))
  else 0

def edgeDist (i : Fin L) : ℕ := min i.val (L-1-i.val)

def rowMajorant (d : ℕ) (x : ℤ) : ℝ :=
  min (16 * rate p ^ x.natAbs) (144 * rate p ^ (d-x.natAbs))

theorem rowEntry_error (i : Fin L) (x : ℤ) :
    ‖rowEntry p q i x - densityPair p q x‖ ≤ rowMajorant p (edgeDist i) x := by
  have hp := rate_pos p
  have hh := densityPair_bound p q x
  unfold rowEntry rowMajorant
  split
  · next hx =>
    have h := density_cov_tail p q (openSites L) (openSites_mem_box (openPos_mem i))
      (openSites_mem_box hx)
    rw [add_sub_cancel_left] at h
    apply le_min
    · exact (norm_sub_le _ _).trans (by linarith)
    · simp only [openPos, openSites, Finset.mem_Icc] at hx
      have hi := bulk_cov_error p q (N := edgeDist i - x.natAbs)
        (a := openPos i) (b := openPos i + x) (L := L)
        (by unfold openPos edgeDist; omega) (by unfold openPos edgeDist; omega)
        (by unfold openPos edgeDist; omega) (by unfold openPos edgeDist; omega)
      rwa [add_sub_cancel_left] at hi
  · next hx =>
    have hz : edgeDist i - x.natAbs = 0 := by
      simp only [openPos, openSites, Finset.mem_Icc] at hx
      unfold edgeDist
      omega
    rw [zero_sub, norm_neg, hz, pow_zero]
    exact le_min (by linarith [norm_nonneg (densityPair p q x)])
      (by linarith [pow_le_one₀ hp.le (rate_lt_one p).le (n := x.natAbs)])

lemma rowMajorant_bound (d : ℕ) (x : ℤ) :
    ‖rowMajorant p d x‖ ≤ 16 * rate p ^ x.natAbs := by
  have hp := rate_pos p
  unfold rowMajorant
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact min_le_left _ _

lemma summable_rowMajorant (d : ℕ) : Summable (rowMajorant p d) := by
  have h : Summable (fun x : ℤ => rate p ^ x.natAbs) := by
    simpa only [Nat.sub_zero] using (hasSum_interval_rate p 0).summable
  exact (h.mul_left 16).of_norm_bounded (rowMajorant_bound p d)

def rowError (d : ℕ) := ∑' x : ℤ, rowMajorant p d x

theorem rowError_nonneg (d : ℕ) : 0 ≤ rowError p d := by
  have hp := rate_pos p
  exact tsum_nonneg fun x => by unfold rowMajorant; positivity

theorem rowError_tendsto : Tendsto (rowError p) atTop (𝓝 0) := by
  have hs : Summable (fun x : ℤ => rate p ^ x.natAbs) := by
    simpa only [Nat.sub_zero] using (hasSum_interval_rate p 0).summable
  have hc (x : ℤ) : Tendsto (fun d => rowMajorant p d x) atTop (𝓝 0) := by
    have hp := rate_pos p
    have ht := ((rate_tendsto p).comp (tendsto_sub_atTop_nat x.natAbs)).const_mul 144
    rw [mul_zero] at ht
    exact squeeze_zero (fun _ => by unfold rowMajorant; positivity)
      (fun _ => min_le_right _ _) ht
  simpa only [tsum_zero] using! tendsto_tsum_of_dominated_convergence
    (f := rowMajorant p) (g := fun _ : ℤ => (0:ℝ)) (hs.mul_left 16) hc
    (Eventually.of_forall (rowMajorant_bound p))

theorem rowEntry_sum (i : Fin L) :
    openCov p (density Fock.annihilator q i) (openDensity q L) =
      ∑' x : ℤ, rowEntry p q i x := by
  rw [openDensity, openCov_sum_right]
  let T := (Finset.univ : Finset (Fin L)).image (fun k => openPos k - openPos i)
  have hz (x : ℤ) (hx : x ∉ T) : rowEntry p q i x = 0 := by
    rw [rowEntry]
    apply ite_eq_right
    intro hm
    apply hx
    rw [openSites, Finset.mem_Icc] at hm
    refine Finset.mem_image.mpr ⟨⟨(openPos i + x - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [openPos] at hm ⊢
    omega
  rw [tsum_eq_sum hz]
  unfold T
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k _
    rw [rowEntry, add_sub_cancel, ite_eq_left (openPos_mem _)]
    exact openMatch_cov p (openMatch_density q _) (openMatch_density q _)
  · intro a _ b _ he
    change openPos a - openPos i = openPos b - openPos i at he
    exact openPos_injective L (by omega)

theorem rowBulk_bound (i : Fin L) :
    ‖openCov p (density Fock.annihilator q i) (openDensity q L) -
      ∑' x, densityPair p q x‖ ≤ rowError p (edgeDist i) := by
  have hs := summable_rowMajorant p (edgeDist i)
  have hd := hs.of_norm_bounded (rowEntry_error p q i)
  have h : Summable (densityPair p q) := by
    have hg : Summable (fun x : ℤ => rate p ^ x.natAbs) := by
      simpa only [Nat.sub_zero] using (hasSum_interval_rate p 0).summable
    exact (hg.mul_left 8).of_norm_bounded (densityPair_bound p q)
  have h' : Summable (rowEntry p q i) :=
    (hd.add h).congr fun x => sub_add_cancel _ _
  rw [rowEntry_sum, ← h'.tsum_sub h]
  exact (norm_tsum_le_tsum_norm hd.norm).trans (hd.norm.tsum_le_tsum (rowEntry_error p q i) hs)

end Hubbard.Line

module

public import Hubbard.RingOpen
public import Hubbard.LineKMS

/-!
# Complex-time locality at a boundary

Folding the two ends of the interval brings a periodic fermionic bond
into a single layer. Deleting the outer layers gives a *common* approximant
for any two admissible boundary terms. The estimate is uniform on each
closed complex disk, with arbitrary geometric decay in the distance.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open ExpLocality

variable (p : Model) {n m r : ℕ} {B C X : Mat n} {T u : ℝ} {z : ℂ}

def seamAct (B : Mat n) (z : ℂ) (X : Mat n) : Mat n :=
  exp (z • (H p n (box n) + B)) * X * exp (-(z • (H p n (box n) + B)))

theorem seamAct_zero (z : ℂ) (Y : Family) (n : ℕ) :
    seamAct p 0 z (Y n) = act p z Y n := by
  simp only [seamAct, add_zero, act, conj]

theorem folded_near (hb : IsSeam p B) (hx : X ∈ supp n (box m : Set ℤ)) (z : ℂ) :
    Near (fun j => z • folded p B j) 0 m X := by
  intro j hj
  apply Commute.smul_left
  by_cases hj' : 0 ≤ j
  · refine (folded_supported p hb j).comm (Set.disjoint_left.mpr ?_) hx
    rw [sub_zero, abs_of_nonneg hj'] at hj
    intro i hi hi'
    simp only [shell, Set.mem_ofPred_eq] at hi
    rw [Finset.mem_coe, mem_box] at hi'
    omega
  · simp only [folded, ite_eq_right hj', Commute.zero_left]

def seamMajorant (T u : ℝ) (m : ℕ) :=
  4 * majorant (4 * (T * (5 * strength p.U p.μ p.h))) m (2*u)

theorem seamMajorant_pos (T u : ℝ) (m : ℕ) : 0 < seamMajorant p T u m :=
  mul_pos (by norm_num) (majorant_pos _ _ _)

def innerAct (k : ℕ) (z : ℂ) (X : Mat n) : Mat n :=
  let K := ∑ j ∈ Finset.Ico (0:ℤ) k, z • folded p (0 : Mat n) j
  exp K * X * exp (-K)

theorem seamAct_inner_le (hb : IsSeam p B) (hx : X ∈ supp n (box m : Set ℤ))
    (hn : m+r+1 ≤ n) (hz : ‖z‖ ≤ T) (hu : 1 ≤ u) :
    ‖seamAct p B z X - innerAct p (m+r) z X‖ ≤
      seamMajorant p T u m * ‖X‖ * u⁻¹^r := by
  let h := fun j => z • folded p B j
  let K := T * (5 * strength p.U p.μ p.h)
  have ht := (norm_nonneg _).trans hz
  have hk : 0 ≤ K := mul_nonneg ht (mul_nonneg (by norm_num) (strength_nonneg _ _ _))
  have hh (i : ℤ) : ‖h i‖ ≤ K := by
    unfold h
    rw [norm_smul]
    exact mul_le_mul hz (folded_norm p hb i) (norm_nonneg _) ht
  have hc (i j : ℤ) (hij : 1 < |i-j|) : Commute (h i) (h j) :=
    ((folded_comm p hb hij).smul_left _).smul_right _
  have hnz : Near h 0 0 0 := fun _ _ => Commute.zero_right _
  have h0 := (norm_zero (E := Mat n)).le.trans hk
  have heq (i : ℤ) (hi : |i-0| < ((m+r : ℕ) : ℤ)) :
      i ∈ Finset.Icc (0:ℤ) n ↔ i ∈ Finset.Ico (0:ℤ) (m+r : ℕ) := by
    rw [abs_lt] at hi
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsum : (∑ i ∈ Finset.Icc (0:ℤ) n, h i) = z • (H p n (box n) + B) := by
    unfold h
    rw [← Finset.smul_sum, folded_sum p (by omega)]
  have hsum' : (∑ i ∈ Finset.Ico (0:ℤ) (m+r : ℕ), h i) =
      ∑ i ∈ Finset.Ico (0:ℤ) (m+r : ℕ), z • folded p (0 : Mat n) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    unfold h
    rw [folded_eq_zeroSeam p B (by omega : i < (n:ℤ)-1)]
  have hd := two_sided_sub_le _ _ r hk hh hc h0 h0 hnz hnz (folded_near p hb hx z) hu heq
  simpa only [add_zero, hsum, hsum', seamAct, innerAct, seamMajorant] using hd

theorem seamAct_sub_le (hb : IsSeam p B) (hc : IsSeam p C)
    (hx : X ∈ supp n (box m : Set ℤ)) (hn : m+r+1 ≤ n) (hz : ‖z‖ ≤ T) (hu : 1 ≤ u) :
    ‖seamAct p B z X - seamAct p C z X‖ ≤
      2 * (seamMajorant p T u m * ‖X‖ * u⁻¹^r) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (innerAct p (m+r) z X) _).trans ?_
  rw [norm_sub_rev _ (seamAct p C z X), two_mul (seamMajorant p T u m * ‖X‖ * u⁻¹^r)]
  exact add_le_add (seamAct_inner_le p hb hx hn hz hu) (seamAct_inner_le p hc hx hn hz hu)

end Hubbard.Line

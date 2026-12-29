module

public import Hubbard.LineGibbsMultiplication
public import Hubbard.LineInterior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Cut dynamics in the full Gibbs norm

We compare each cut directly with the full isometric evolution. The
commutator at a cut vanishes on the evolution cut one site further right.
This closes a two-term recursion using the same Gibbs norm at every step.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.GibbsLR
open Thermal

variable (p : Model) {n : ℕ}

theorem cut_mem {i : ℤ} {X : Mat n} (hx : X ∈ supp n (Set.Ioi i)) (t : ℝ) :
    cut p i t X ∈ supp n (Set.Ioi i) := by
  let S := (box n).erase i
  have hi : i ∉ S := Finset.notMem_erase _ _
  have hs : after S i ⊆ S := Finset.filter_subset _ _
  rw [cut, ← conj_evolve, conj_restrict p _ hs (after_mem hi) _ hx, conj]
  · have hm := H_mem p (n := n) (after_mem hi)
    exact mul_mem (mul_mem (supp_exp ((supp n _).smul_mem hm _)) hx)
      (supp_exp (neg_mem ((supp n _).smul_mem hm _)))
  · intro j hj
    obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    have hji : j < i := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨hj, not_lt.mpr h⟩)
    simp only [Set.mem_Ioi]
    omega

attribute [-instance] Thermal.instGibbsModuleReal Thermal.instGibbsInnerReal
  Thermal.instGibbsScalarTower in
theorem g_comparison (K X : Mat n) (r : ℕ) (C : ℝ)
    (hc : ∀ u : ℝ, g p ((K-H p n (box n)) * evolve u K X -
      evolve u K X * (K-H p n (box n))) ≤ C * |u| ^ r) (t : ℝ) :
    g p (evolve t K X - evolve t (H p n (box n)) X) ≤ C * |t| ^ (r+1) / (r+1 : ℝ) := by
  let _ : NormedSpace ℝ (Full p n) := NormedSpace.restrictScalars ℝ ℂ _
  let L := H p n (box n)
  let f (s : ℝ) := encode p n (evolve (-(s*t)) L (evolve (s*t) K X) - X)
  let D (s : ℝ) := (K-L) * evolve (s*t) K X - evolve (s*t) K X * (K-L)
  let f' (s : ℝ) := t • encode p n (evolve (-(s*t)) L (Complex.I • D s))
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    have hu : HasDerivAt (fun x : ℝ => x*t) t s := by
      simpa using (hasDerivAt_id' s).mul_const t
    exact (((encode p n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
      (deriv_comparison K L X (s*t))).scomp s hu
  let B (s : ℝ) := C * |t| ^ (r+1) / (r+1 : ℝ) * s ^ (r+1)
  have hb (s : ℝ) : HasDerivAt B (C * |t| ^ (r+1) * s^r) s := by
    refine ((hasDerivAt_pow (r+1) s).const_mul (C * |t| ^ (r+1) / (r+1 : ℝ))).congr_deriv ?_
    rw [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f, B, evolve_zero]
  have hbound (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) : ‖f' s‖ ≤ C * |t| ^ (r+1) * s^r := by
    dsimp only [f', L]
    rw [norm_smul, Real.norm_eq_abs, norm_encode, g_evolve, ← norm_encode,
      map_smul, norm_smul, Complex.norm_I, one_mul, norm_encode]
    refine (mul_le_mul_of_nonneg_left (hc (s*t)) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hs.1, mul_pow, pow_succ]
    ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).hasDerivWithinAt) h0 hb hbound (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, B, one_mul, one_pow, mul_one, norm_encode] at h1
  rw [← g_evolve p (-t)]
  have he (Y Z : Mat n) : evolve (-t) L (Y-Z) = evolve (-t) L Y - evolve (-t) L Z := by
    simp only [evolve, mul_sub, sub_mul]
  rw [he, evolve_neg]
  exact h1

theorem diff_H (n : ℕ) (i : ℤ) :
    H p n ((box n).erase i) - H p n (box n) = -term n p.U p.μ p.h i := by
  by_cases hi : i ∈ box n
  · have h : H p n ((box n).erase i) + term n p.U p.μ p.h i = H p n (box n) :=
      Finset.sum_erase_add _ _ hi
    rw [← h, sub_add_cancel_left]
  · rw [Finset.erase_eq_of_notMem hi, sub_self, term, ite_eq_right hi, neg_zero]

theorem g_comm_cut {i : ℤ} {X : Mat n} (hx : X ∈ supp n (Set.Ioi (i+1))) (u : ℝ) :
    g p ((H p n ((box n).erase i) - H p n (box n)) * cut p i u X -
      cut p i u X * (H p n ((box n).erase i) - H p n (box n))) ≤
        multiplier p * g p (cut p i u X - cut p (i+1) u X) := by
  let B := term n p.U p.μ p.h i
  let Y := cut p i u X
  let Z := cut p (i+1) u X
  have hZ : Commute B Z := term_comm _ _ _ (by simp) (by simp) (cut_mem p hx u)
  rw [diff_H, neg_mul, mul_neg, neg_sub_neg, g_sub_rev]
  have he : B * (Y-Z) - (Y-Z) * B = B*Y - Y*B := by
    rw [mul_sub, sub_mul, hZ.eq, sub_sub_sub_cancel_right]
  change g p (B*Y - Y*B) ≤ _
  rw [← he]
  exact g_term_comm p i (Y-Z)

def speed := 2 * multiplier p
def amplitude := cutBound p ^ 2 + 1

theorem speed_nonneg : 0 ≤ speed p := mul_nonneg (by norm_num) (multiplier_nonneg p)
theorem amplitude_pos : 0 < amplitude p := by unfold amplitude; positivity

theorem cut_error {i : ℤ} {X : Mat n} (r : ℕ) (hx : X ∈ supp n (Set.Ioi (i+r))) (t : ℝ) :
    g p (cut p i t X - evolve t (H p n (box n)) X) ≤
      amplitude p * g p X * ((speed p * |t|) ^ r / r.factorial) := by
  induction r generalizing i t with
  | zero =>
    refine (g_sub p _ _).trans ?_
    rw [g_evolve, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      amplitude, add_mul, one_mul]
    exact add_le_add (g_cut p i t X) le_rfl
  | succ r ih =>
    have hc (u : ℝ) :
        g p ((H p n ((box n).erase i)-H p n (box n)) * cut p i u X -
          cut p i u X * (H p n ((box n).erase i)-H p n (box n))) ≤
          (speed p * (amplitude p * g p X) * speed p ^ r / r.factorial) * |u| ^ r := by
      have h₁ := ih (i := i) (supp_mono (Set.Ioi_subset_Ioi (by omega)) hx) u
      have h₂ := ih (i := i+1) (supp_mono (Set.Ioi_subset_Ioi (by omega)) hx) u
      let Z := evolve u (H p n (box n)) X
      have hm := g_sub p (cut p i u X - Z) (cut p (i+1) u X - Z)
      rw [sub_sub_sub_cancel_right] at hm
      have hd := hm.trans (add_le_add h₁ h₂)
      refine (g_comm_cut p (i := i) (supp_mono (Set.Ioi_subset_Ioi (by omega)) hx) u).trans
        ((mul_le_mul_of_nonneg_left hd (multiplier_nonneg p)).trans_eq ?_)
      rw [mul_pow, speed]
      ring
    refine (g_comparison p (H p n ((box n).erase i)) X r _ hc t).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem cut_exponential {i : ℤ} {X : Mat n} (r : ℕ)
    (hx : X ∈ supp n (Set.Ioi (i+r))) (t : ℝ) :
    g p (cut p i t X - evolve t (H p n (box n)) X) ≤
      amplitude p * g p X * Real.exp (speed p * Real.exp 1 * |t| - r) :=
  (cut_error p r hx t).trans (mul_le_mul_of_nonneg_left
    (Thermal.factorial_bound_exp _ (speed_nonneg p) t r)
    (mul_nonneg (amplitude_pos p).le (g_nonneg p _)))

end Hubbard.Line.GibbsLR

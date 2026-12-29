module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith

/-!
# Interpolation from real spectral parameters

On the equispaced grid in `[-2r,2r]`, the Lagrange weights for evaluation
at `r(1+i)` reproduce every polynomial of degree at most `N`. Their sum
of absolute values is bounded by `(2N)^N/N!`, hence by `exp (2N)`.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceNodes
open Finset Polynomial

def node (r : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ := -2*r + 4*r*i.val/N

def target (r : ℝ) : ℂ := (r : ℂ) * (1 + Complex.I)

def weight (r : ℝ) (N : ℕ) (i : Fin (N+1)) : ℂ :=
  ∏ j ∈ univ.erase i,
    (target r - (node r N j : ℂ)) / ((node r N i : ℂ) - (node r N j : ℂ))

variable {r : ℝ} {N : ℕ}

theorem node_strictMono (hr : 0 < r) (hN : 1 ≤ N) : StrictMono (node r N) := by
  intro i j hij
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left he
    (show 0 < 4*r by positivity)) hp) _

theorem node_injective (hr : 0 < r) (hN : 1 ≤ N) : Function.Injective (node r N) :=
  (node_strictMono hr hN).injective

theorem abs_node_le (hr : 0 < r) (hN : 1 ≤ N) (i : Fin (N+1)) : |node r N i| ≤ 2*r := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hu : 4*r*i.val/N ≤ 4*r :=
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hi (by positivity))
  have hl : 0 ≤ 4*r*i.val/N := by positivity
  unfold node
  rw [abs_le]
  constructor <;> linarith

theorem weight_eq_eval (r : ℝ) (N : ℕ) (i : Fin (N+1)) :
    weight r N i = (Lagrange.basis univ (fun j => (node r N j : ℂ)) i).eval (target r) := by
  rw [weight, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv, mul_comm]

/-- Polynomial reproduction at the nonreal target. -/
theorem interpolate (hr : 0 < r) (hN : 1 ≤ N) (p : ℂ[X]) (hp : p.natDegree ≤ N) :
    ∑ i, weight r N i * p.eval (node r N i : ℂ) = p.eval (target r) := by
  have hinj : Function.Injective (fun i => (node r N i : ℂ)) :=
    Complex.ofReal_injective.comp (node_injective hr hN)
  have hd : p.degree < ↑(univ : Finset (Fin (N+1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hp
  have he := congrArg (Polynomial.eval (target r)) (Lagrange.eq_interpolate hinj.injOn hd).symm
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  rw [eval_mul, eval_C, weight_eq_eval, mul_comm]

theorem sum_weight_pow (hr : 0 < r) (hN : 1 ≤ N) (q : ℕ) (hq : q ≤ N) :
    ∑ i, weight r N i * (node r N i : ℂ)^q = (target r)^q := by
  simpa only [eval_pow, eval_X] using interpolate hr hN (X^q) (by simpa using hq)

/-! ## The two factorials in the denominator -/

private lemma gap_product (i : Fin (N+1)) :
    (∏ j ∈ univ.erase i, |(i.val : ℝ) - j.val|) =
      (i.val.factorial : ℝ) * ((N-i.val).factorial : ℝ) := by
  let s := univ.filter fun j : Fin (N+1) => j.val < i.val
  let t := univ.filter fun j : Fin (N+1) => i.val < j.val
  have hu : univ.erase i = s ∪ t := by
    ext j
    simp only [s, t, mem_union, mem_erase, mem_filter, mem_univ, true_and, and_true,
      ne_eq, Fin.ext_iff]
    omega
  have hd : Disjoint s t := by
    refine disjoint_left.mpr fun j hs ht => ?_
    exact (mem_filter.mp hs).2.not_gt (mem_filter.mp ht).2
  rw [hu, prod_union hd, ← prod_Ico_id_eq_factorial, ← prod_Ico_id_eq_factorial,
    Nat.cast_prod, Nat.cast_prod]
  congr 1
  · refine prod_bij (fun j _ => i.val-j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have := (mem_filter.mp hj).2
      rw [mem_Ico]; omega
    · intro j hj k hk he
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Ico] at hd
      refine ⟨⟨i.val-d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      have hji := (mem_filter.mp hj).2.le
      rw [Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
  · refine prod_bij (fun j _ => j.val-i.val) ?_ ?_ ?_ ?_
    · intro j hj
      have := (mem_filter.mp hj).2
      rw [mem_Ico]; omega
    · intro j hj k hk he
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Ico] at hd
      refine ⟨⟨i.val+d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      have hij := (mem_filter.mp hj).2.le
      rw [abs_sub_comm, Nat.cast_sub hij, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]

theorem denominator (hr : 0 < r) (hN : 1 ≤ N) (i : Fin (N+1)) :
    (∏ j ∈ univ.erase i, ‖(node r N i : ℂ) - (node r N j : ℂ)‖) =
      (4*r/N)^N * ((i.val.factorial : ℝ) * ((N-i.val).factorial : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hd (j : Fin (N+1)) :
      ‖(node r N i : ℂ) - (node r N j : ℂ)‖ = (4*r/N) * |(i.val : ℝ) - j.val| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show node r N i - node r N j = (4*r/N) * ((i.val : ℝ) - j.val) by unfold node; ring,
      abs_mul, abs_of_pos (show 0 < 4*r/N by positivity)]
  simp only [hd, prod_mul_distrib, gap_product, prod_const, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]

theorem norm_target_le (hr : 0 < r) : ‖target r‖ ≤ 2*r := by
  rw [target, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h := norm_add_le (1 : ℂ) Complex.I
  rw [show ‖(1 : ℂ)‖ = 1 by simp [Complex.norm_def], Complex.norm_I] at h
  exact (mul_le_mul_of_nonneg_left h hr.le).trans (by linarith)

theorem norm_weight_le (hr : 0 < r) (hN : 1 ≤ N) (i : Fin (N+1)) :
    ‖weight r N i‖ ≤ ((N : ℝ)^N / N.factorial) * N.choose i.val := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (∏ j ∈ univ.erase i, ‖target r - (node r N j : ℂ)‖) ≤ (4*r)^N := by
    have h (j : Fin (N+1)) : ‖target r - (node r N j : ℂ)‖ ≤ 4*r := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [norm_target_le hr, abs_node_le hr hN j]
    refine (prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => h j)).trans ?_
    simp [card_erase_of_mem]
  rw [weight, Complex.norm_prod]
  simp only [Complex.norm_div, prod_div_distrib, denominator hr hN i]
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [div_mul_eq_div_div, ← div_pow, show 4*r/(4*r/N) = (N : ℝ) by field_simp]
  have hfac : (N.choose i.val : ℝ) * ((i.val.factorial : ℝ) * ((N-i.val).factorial : ℝ)) =
      (N.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)
  rw [div_eq_iff (by positivity), mul_assoc, hfac, div_mul_cancel₀ _ (by positivity)]

/-- The binomial sum combines the individual bounds into a single
term of the exponential series with argument `2N`. -/
theorem sum_norm_weight_le (hr : 0 < r) (hN : 1 ≤ N) :
    ∑ i, ‖weight r N i‖ ≤ Real.exp (2 * (N : ℝ)) := by
  have hs : (∑ i : Fin (N+1), (N.choose i.val : ℝ)) = (2 : ℝ)^N := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => N.choose i), Nat.sum_range_choose]
    push_cast
    rfl
  refine (sum_le_sum (fun i _ => norm_weight_le hr hN i)).trans ?_
  rw [← Finset.mul_sum, hs, div_mul_eq_mul_div, mul_comm ((N : ℝ)^N), ← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (by positivity) N

end Hubbard.TraceNodes

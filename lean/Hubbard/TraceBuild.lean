module

public import Hubbard.TraceBuildTerms

/-!
# Degree and absolute coefficient mass of the substituted test

We first bound the logarithm of the mass of each real linear form by
`4*(N+1)*(taylorDegree N+1)`. Squaring and taking the logarithm polynomial
then costs only a further factor linear in `logDegree N+1` in this bound.
The same integer budget controls the weighted degree of every word.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceBudget
open TraceSystem Real
open Finset (range)

namespace Build

def formCost (N : ℕ) := 4 * (N+1) * (taylorDegree N+1)

private theorem mass_input (j : ℕ) : mass (input j) ≤ 2 := by
  unfold input
  split <;> norm_num

private theorem mass_nodeTerms {a : ℝ} {N : ℕ} (ha : |a| ≤ 2*(N : ℝ)) (d : ℕ) :
    mass (nodeTerms a d) ≤ exp ((d : ℝ) + ((d : ℝ)*(2*(N : ℝ)) + 1)) := by
  have hab : |a| ≤ exp (2*(N : ℝ)) := by linarith [add_one_le_exp (2*(N : ℝ))]
  have h₁ : 1 ≤ exp (2*(N : ℝ)) := one_le_exp_iff.mpr (by positivity)
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have ht (j : ℕ) (hj : j ∈ range (d+1)) :
      mass (scale (a^j) (input j)) ≤ exp ((d : ℝ)*(2*(N : ℝ)) + 1) := by
    rw [mass_scale, abs_pow, exp_add, exp_nat_mul]
    exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg a) hab j).trans
      (pow_le_pow_right₀ h₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      ((mass_input j).trans h₂) (mass_nonneg _) (by positivity)
  rw [nodeTerms, mass_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, exp_add (d : ℝ)]
  exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

variable {r : ℝ} {N : ℕ}

theorem mass_linearForm (hr : 1 ≤ r) (hN : r^2 ≤ (N : ℝ))
    (f : ℂ → ℝ) (hf : ∀ w, |f w| ≤ ‖w‖) :
    mass (linearForm r N f) ≤ exp (formCost N : ℝ) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hrN := (le_self_pow₀ hr (by decide : 2 ≠ 0)).trans hN
  have hn : 1 ≤ N := by exact_mod_cast hr.trans hrN
  let t := (taylorDegree N : ℝ)
  let M := exp (t + (t*(2*(N : ℝ)) + 1))
  have hn' (i : Fin (N+1)) :
      mass (nodeTerms (TraceNodes.node r N i) (taylorDegree N)) ≤ M :=
    mass_nodeTerms ((TraceNodes.abs_node_le hr₀ hn i).trans
      (mul_le_mul_of_nonneg_left hrN (by norm_num))) _
  rw [linearForm, mass_sum]
  calc
    _ ≤ ∑ i, ‖TraceNodes.weight r N i‖ * M := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mass_scale]
      exact mul_le_mul (hf _) (hn' i) (mass_nonneg _) (norm_nonneg _)
    _ ≤ exp (2*(N : ℝ)) * M := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (TraceNodes.sum_norm_weight_le hr₀ hn) (exp_pos _).le
    _ ≤ exp (formCost N : ℝ) := by
      unfold M t formCost
      rw [← exp_add, exp_le_exp]
      push_cast
      have h₀ := Nat.cast_nonneg (α := ℝ) N
      have ht := Nat.cast_nonneg (α := ℝ) (taylorDegree N)
      linarith [mul_nonneg h₀ ht]

private theorem one_le_cap (N : ℕ) : 1 ≤ cap N := le_add_of_nonneg_right (sq_nonneg _)

theorem mass_logBase (hr : 1 ≤ r) (hN : r^2 ≤ (N : ℝ)) :
    mass (logBase r N) ≤ exp (2*(formCost N : ℝ) + 3) := by
  have hs (f : ℂ → ℝ) (hf : ∀ w, |f w| ≤ ‖w‖) :
      mass (linearForm r N f)^2 ≤ exp (2*(formCost N : ℝ)) := by
    rw [two_mul, exp_add, ← sq]
    exact pow_le_pow_left₀ (mass_nonneg _) (mass_linearForm hr hN f hf) _
  rw [logBase, mass_add, mass_const, abs_one, mass_scale, abs_neg, abs_inv,
    abs_of_pos (zero_lt_one.trans_le (one_le_cap N))]
  refine (add_le_add le_rfl (mul_le_of_le_one_left (mass_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_cap N)))).trans ?_
  rw [mass_add, mass_const, abs_one, mass_add, mass_power, mass_power, exp_add]
  have h₁ : 1 ≤ exp (2*(formCost N : ℝ)) := one_le_exp_iff.mpr (by positivity)
  have h₄ : 4 ≤ exp 3 := by linarith [add_one_le_exp 3]
  linarith only [h₁, hs Complex.re Complex.abs_re_le_norm, hs Complex.im Complex.abs_im_le_norm,
    mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem mass_logTerms {P : Terms} {a : ℝ} (ha : 0 ≤ a) (h : mass P ≤ exp a) (n : ℕ) :
    mass (logTerms n P) ≤ exp ((n : ℝ)*(a+1)) := by
  have ht (i : ℕ) (hi : i ∈ range n) :
      mass (scale ((i : ℝ)+1)⁻¹ (power P (i+1))) ≤ exp a ^ n := by
    rw [mass_scale, abs_inv, abs_of_pos (by positivity : 0 < (i : ℝ)+1)]
    refine (mul_le_of_le_one_left (mass_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans ?_
    rw [mass_power]
    exact (pow_le_pow_left₀ (mass_nonneg P) h _).trans
      (pow_le_pow_right₀ (one_le_exp_iff.mpr ha) (Finset.mem_range.mp hi))
  rw [logTerms, mass_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_add, mul_one, exp_add, exp_nat_mul, mul_comm (exp a ^ n)]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp n]) (by positivity)

theorem constant_bound (hN : r^2 ≤ (N : ℝ)) :
    |log (cap N) - r^2| ≤ exp (formCost N : ℝ) := by
  have hc : log (cap N) ≤ 4 + 4*(N : ℝ) := by
    apply (log_le_iff_le_exp (zero_lt_one.trans_le (one_le_cap N))).mpr
    have h₁ : 1 ≤ exp (4*(N : ℝ)) := one_le_exp_iff.mpr (by positivity)
    have h₅ : 5 ≤ exp 4 := by linarith [add_one_le_exp 4]
    rw [cap, mul_pow, sq (exp _), ← exp_add, show 2*(N : ℝ)+2*N = 4*N by ring, exp_add]
    linarith only [h₁, mul_le_mul_of_nonneg_right h₅ (zero_le_one.trans h₁)]
  have ha : 4 + 4*(N : ℝ) ≤ (formCost N : ℝ) := by
    unfold formCost
    push_cast
    rw [show 4 + 4*(N : ℝ) = 4*((N : ℝ)+1) by ring]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  rw [abs_le]
  constructor <;> linarith [log_nonneg (one_le_cap N), sq_nonneg r, add_one_le_exp (formCost N)]

private theorem add_exp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp a + exp b ≤ exp (a+b+1) := by
  have h₁ : exp a ≤ exp (a+b) := exp_le_exp.mpr (le_add_of_nonneg_right hb)
  have h₂ : exp b ≤ exp (a+b) := exp_le_exp.mpr (le_add_of_nonneg_left ha)
  rw [exp_add (a+b)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (a+b)).le]

end Build

open Build

/-- A common integer budget for the degree and the logarithm of the mass. -/
def buildDegree (N : ℕ) := (logDegree N + 1) * (2 * formCost N + 4)

theorem mass_build {r : ℝ} {N : ℕ} (hr : 1 ≤ r) (hN : r^2 ≤ (N : ℝ)) :
    mass (build r N) ≤ exp (buildDegree N : ℝ) := by
  have h₂ : 1 ≤ 2*r := by linarith
  rw [build, mass_scale, abs_inv, abs_of_pos (zero_lt_one.trans_le h₂)]
  refine (mul_le_of_le_one_left (mass_nonneg _) (inv_le_one_of_one_le₀ h₂)).trans ?_
  rw [mass_add, mass_const, mass_scale, abs_neg, abs_one, one_mul]
  refine (add_le_add (constant_bound hN)
    (mass_logTerms (by positivity) (mass_logBase hr hN) (logDegree N))).trans ?_
  refine (Build.add_exp_le (by positivity) (by positivity)).trans (exp_le_exp.mpr ?_)
  unfold buildDegree
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (formCost N)]

theorem valid_buildDegree (r : ℝ) (N : ℕ) : Valid (buildDegree N) (build r N) := by
  refine (valid_build r N).mono (Nat.mul_le_mul (Nat.le_succ _) ?_)
  have h : taylorDegree N ≤ formCost N := by
    unfold formCost
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  omega

private theorem ceil_exp_bound {a : ℝ} (ha : 0 ≤ a) : (⌈exp a⌉₊ : ℝ) + 1 ≤ exp (a+2) := by
  have h₁ := one_le_exp_iff.mpr ha
  have h₃ : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  rw [exp_add]
  linarith [Nat.ceil_lt_add_one (exp_pos a).le, mul_le_mul_of_nonneg_left h₃ (exp_pos a).le]

theorem buildDegree_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) :
    (buildDegree N : ℝ) ≤ exp (46*(N : ℝ)) := by
  have hL : (logDegree N : ℝ)+1 ≤ exp (10*(N : ℝ)+2) := ceil_exp_bound (by positivity)
  have hT : (taylorDegree N : ℝ)+1 ≤ exp (20*(N : ℝ)+2) := ceil_exp_bound (by positivity)
  have h₁₂ : 12 ≤ exp 11 := by linarith [add_one_le_exp 11]
  have hc : 2*(formCost N : ℝ)+4 ≤ 12*((N : ℝ)+1)*((taylorDegree N : ℝ)+1) := by
    unfold formCost
    push_cast
    have h₀ := Nat.cast_nonneg (α := ℝ) N
    have ht := Nat.cast_nonneg (α := ℝ) (taylorDegree N)
    linarith [mul_nonneg h₀ ht]
  unfold buildDegree
  push_cast
  refine (mul_le_mul hL (hc.trans (mul_le_mul
    (mul_le_mul h₁₂ (add_one_le_exp N) (by positivity) (exp_pos _).le)
    hT (by positivity) (by positivity))) (by positivity) (exp_pos _).le).trans ?_
  simp only [← exp_add, exp_le_exp]
  linarith

/-- The actual substituted polynomial fits the moment proposition with
a budget at most exponential in the interpolation order. -/
theorem build_budget :
    ∃ C ≥ (1 : ℝ), ∀ r : ℝ, 1 ≤ r → ∀ N : ℕ, r^2 ≤ (N : ℝ) →
      ∃ d : ℕ, (d : ℝ) ≤ exp (C*(N : ℝ)) ∧ Valid d (build r N) ∧
        mass (build r N) ≤ exp ((d : ℝ)^2) := by
  refine ⟨46, by norm_num, ?_⟩
  intro r hr N hN
  have hn : 1 ≤ (N : ℝ) := (one_le_pow₀ hr).trans hN
  have hd : 1 ≤ (buildDegree N : ℝ) := by
    have : 0 < buildDegree N := by unfold buildDegree; positivity
    exact_mod_cast this
  exact ⟨buildDegree N, buildDegree_le hn, valid_buildDegree r N,
    (mass_build hr hN).trans (exp_le_exp.mpr (le_self_pow₀ hd (by decide)))⟩

end Hubbard.TraceBudget

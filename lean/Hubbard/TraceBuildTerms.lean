module

public import Hubbard.TraceBudget
public import Hubbard.TraceInterpValue
public import Hubbard.TraceLog

/-!
# Substituting the interpolated Taylor trace in the logarithm

Both linear forms use the same real Taylor values at the interpolation
nodes. Only their weights differ. The zeroth trace coefficient is the
constant two, so no word in the resulting test contains index zero.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceBudget
open MeasureTheory TraceBrownian TraceSystem
open Finset (range univ)

namespace Build

def input (j : ℕ) : Terms := if j = 0 then const 2 else var j

def nodeTerms (a : ℝ) (d : ℕ) : Terms :=
  sum (range (d+1)) fun j => scale (a^j) (input j)

def linearForm (r : ℝ) (N : ℕ) (f : ℂ → ℝ) : Terms :=
  sum univ fun i : Fin (N+1) =>
    scale (f (TraceNodes.weight r N i)) (nodeTerms (TraceNodes.node r N i) (taylorDegree N))

/-- The base of the powers in the logarithmic series. -/
def logBase (r : ℝ) (N : ℕ) : Terms :=
  add (const 1) (scale (-(cap N)⁻¹)
    (add (const 1) (add (power (linearForm r N Complex.re) 2)
      (power (linearForm r N Complex.im) 2))))

def logTerms (n : ℕ) (P : Terms) : Terms :=
  sum (range n) fun i => scale ((i : ℝ)+1)⁻¹ (power P (i+1))

theorem valid_nodeTerms (a : ℝ) (d : ℕ) : Valid d (nodeTerms a d) := by
  refine Valid.sum _ _ fun j hj => Valid.scale ?_ _
  have hd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold input
  split
  · exact (Valid.const 2).mono (Nat.zero_le _)
  · next h => exact (Valid.var (Nat.pos_of_ne_zero h)).mono hd

theorem valid_linearForm (r : ℝ) (N : ℕ) (f : ℂ → ℝ) :
    Valid (taylorDegree N) (linearForm r N f) :=
  Valid.sum _ _ fun _ _ => (valid_nodeTerms _ _).scale _

theorem valid_logBase (r : ℝ) (N : ℕ) : Valid (2*taylorDegree N) (logBase r N) := by
  have h := (Valid.const 1).mono (Nat.zero_le (2*taylorDegree N))
  exact h.add ((h.add (((valid_linearForm r N Complex.re).power 2).add
    ((valid_linearForm r N Complex.im).power 2))).scale _)

theorem valid_logTerms {d : ℕ} {P : Terms} (h : Valid d P) (n : ℕ) :
    Valid (n*d) (logTerms n P) :=
  Valid.sum _ _ fun i hi => ((h.power (i+1)).mono
    (Nat.mul_le_mul_right d (Finset.mem_range.mp hi))).scale _

private theorem val_nodeTerms {ω : Ω} (h : ∀ j ξ, ((X j ξ ω).re : ℂ) = X j ξ ω)
    (a : ℝ) (d : ℕ) (ξ : ℝ) :
    (val (nodeTerms a d) (fun j => (X j ξ ω).re) : ℂ) =
      ∑ j ∈ range (d+1), (a : ℂ)^j * X j ξ ω := by
  rw [nodeTerms, val_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_scale, Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases hj : j = 0
  · subst j
    simp [input, X_zero]
  · rw [input, ite_eq_right hj, val_var, h]

theorem val_logBase {ω : Ω} (h : ∀ j ξ, ((X j ξ ω).re : ℂ) = X j ξ ω)
    (r : ℝ) (N : ℕ) (ξ : ℝ) :
    val (logBase r N) (fun j => (X j ξ ω).re) =
      1 - (1 + ‖zCurve r N (taylorDegree N) ω ξ‖^2) / cap N := by
  have he : zCurve r N (taylorDegree N) ω ξ =
      ∑ i, TraceNodes.weight r N i *
        (val (nodeTerms (TraceNodes.node r N i) (taylorDegree N)) (fun j => (X j ξ ω).re) : ℂ) := by
    simp only [zCurve, val_nodeTerms h]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, he]
  simp only [logBase, linearForm, val_add, val_const, val_power, val_sum, val_scale,
    Complex.re_sum, Complex.im_sum, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    sq, div_eq_inv_mul, sub_eq_add_neg, neg_mul]

end Build

open Build

/-- The centered and rescaled polynomial in the positive-index trace variables. -/
def build (r : ℝ) (N : ℕ) : Terms :=
  scale (2*r)⁻¹ (add (const (Real.log (cap N) - r^2))
    (scale (-1) (logTerms (logDegree N) (logBase r N))))

theorem valid_build (r : ℝ) (N : ℕ) :
    Valid (logDegree N * (2*taylorDegree N)) (build r N) :=
  (((Valid.const _).mono (Nat.zero_le _)).add
    ((valid_logTerms (valid_logBase r N) (logDegree N)).scale _)).scale _

/-- The substitution holds simultaneously for all radii, mesh orders and
drifts on the event where all trace coefficients are real. -/
theorem ae_all_build : ∀ᵐ ω ∂prob, ∀ (r : ℝ) (N : ℕ) (ξ : ℝ),
    TraceSystem.poly univ (z (build r N)) (q (build r N)) ξ ω =
      ((TraceLog.approx (cap N) (logDegree N)).eval
        (1 + ‖zCurve r N (taylorDegree N) ω ξ‖^2) - r^2/2) / r := by
  filter_upwards [ae_X_real, ae_all_poly_eq_val] with ω hr hp
  intro r N ξ
  rw [hp, build, val_scale, val_add, val_const, val_scale, logTerms, val_sum,
    TraceLog.approx_eval]
  simp only [val_scale, val_power, val_logBase hr, inv_mul_eq_div]
  rw [div_mul_eq_div_div]
  ring

theorem build_eq (r : ℝ) (_hr : 1 ≤ r) (N : ℕ) (_hN : r^2 ≤ (N : ℝ)) :
    ∀ᵐ ω ∂prob, ∀ ξ : ℝ, TraceSystem.poly univ (z (build r N)) (q (build r N)) ξ ω =
      ((TraceLog.approx (cap N) (logDegree N)).eval
        (1 + ‖zCurve r N (taylorDegree N) ω ξ‖^2) - r^2/2) / r :=
  ae_all_build.mono fun _ h => h r N

end Hubbard.TraceBudget

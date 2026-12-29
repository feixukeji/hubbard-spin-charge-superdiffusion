module

public import Hubbard.TraceApproxError
public import Hubbard.TraceBuild

/-!
# A real polynomial with a simultaneous drift error bound

The terms contain no level-zero variable. Both the weighted degree and
the logarithm of the absolute coefficient sum are bounded by the same
integer. The logarithmic polynomial is evaluated on the whole plane;
the exceptional values outside the interpolation disk are included in
the moment bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
namespace Hubbard.TraceBudget
open TraceBrownian TraceSystem

def eval (P : Terms) := TraceSystem.poly univ (z P) (q P)
def slope (P : Terms) := driftValue univ (z P) (q P)

def order (r : ℝ) := ⌈interpNormScale * r^2⌉₊
def approximant (r : ℝ) := build r (order r)
def degree (r : ℝ) := buildDegree (order r)
def costRate := 46 * (interpNormScale + 1)

theorem costRate_pos : 0 < costRate := by
  unfold costRate
  linarith [one_le_interpNormScale]

theorem order_le (r : ℝ) : r^2 ≤ (order r : ℝ) :=
  (le_mul_of_one_le_left (sq_nonneg r) one_le_interpNormScale).trans (Nat.le_ceil _)

theorem valid_approximant (r : ℝ) : Valid (degree r) (approximant r) :=
  valid_buildDegree r _

theorem mass_approximant {r : ℝ} (hr : 1 ≤ r) :
    mass (approximant r) ≤ Real.exp (degree r : ℝ) :=
  mass_build hr (order_le r)

theorem degree_pos (r : ℝ) : 0 < degree r := by unfold degree buildDegree; positivity

theorem degree_le {r : ℝ} (hr : 1 ≤ r) :
    (degree r : ℝ) ≤ Real.exp (costRate * r^2) := by
  refine (buildDegree_le ((one_le_pow₀ hr).trans (order_le r))).trans (Real.exp_le_exp.mpr ?_)
  have hx := Nat.ceil_lt_add_one (show 0 ≤ interpNormScale * r^2 from
    mul_nonneg (zero_le_one.trans one_le_interpNormScale) (sq_nonneg _))
  unfold costRate order
  linarith [one_le_pow₀ (n := 2) hr]

theorem eval_approximant (r : ℝ) :
    ∀ᵐ ω ∂prob, ∀ ξ : ℝ, eval (approximant r) ξ ω = logPoly r (order r) ξ ω :=
  ae_all_build.mono fun _ h => h r _

theorem slope_approximant (r : ℝ) :
    slope (approximant r) =ᵐ[prob] logPoly' r (order r) := by
  filter_upwards [eval_approximant r] with ω h
  exact congrArg (fun g : ℝ → ℝ => deriv g 0) (funext h)

theorem approximation {r : ℝ} (hr : 2 ≤ r) :
    MemLp (eval (approximant r) 0 - f r 0) 4 prob ∧
    MemLp (slope (approximant r) - f' r) 2 prob ∧
    lpNorm (eval (approximant r) 0 - f r 0) 4 prob +
      lpNorm (slope (approximant r) - f' r) 2 prob ≤ 1 / r^2 := by
  have hn : 2 ≤ order r := by
    have : (2:ℝ) ≤ order r := (by nlinarith : (2:ℝ) ≤ r^2).trans (order_le r)
    exact_mod_cast this
  have hv : eval (approximant r) 0 - f r 0 =ᵐ[prob] logPoly r (order r) 0 - f r 0 := by
    filter_upwards [eval_approximant r] with ω h
    exact congrArg (· - f r 0 ω) (h 0)
  have hd := (slope_approximant r).sub (EventuallyEq.refl _ (f' r))
  rw [memLp_congr_ae hv,memLp_congr_ae hd,TraceLp.congr 4 hv,TraceLp.congr 2 hd]
  exact logPoly_error (by linarith) hn (Nat.le_ceil _)

theorem memLp_eval_approximant {r : ℝ} (hr : 2 ≤ r) :
    MemLp (eval (approximant r) 0) 4 prob := by
  simpa only [sub_add_cancel] using (approximation hr).1.add (memLp_f r)

theorem memLp_slope_approximant {r : ℝ} (hr : 2 ≤ r) :
    MemLp (slope (approximant r)) 2 prob := by
  simpa only [sub_add_cancel] using (approximation hr).2.1.add (memLp_f' r)

end Hubbard.TraceBudget

namespace Hubbard.Paper
open TraceBrownian TraceSystem TraceBudget

/-- Lemma on polynomial approximation, valid already for all `r ≥ 2`. -/
theorem polybound :
    ∃ C > (0:ℝ), ∀ r : ℝ, 2 ≤ r → ∃ (n : ℕ) (P : Terms),
      (n:ℝ) ≤ Real.exp (C*r^2) ∧ RingSeries.admissible n univ (z P) (q P) ∧
      MemLp (eval P 0 - f r 0) 4 prob ∧ MemLp (slope P - f' r) 2 prob ∧
      lpNorm (eval P 0 - f r 0) 4 prob + lpNorm (slope P - f' r) 2 prob ≤ 1/r^2 := by
  refine ⟨costRate,costRate_pos,?_⟩
  intro r hr
  have h : 1 ≤ r := by linarith
  exact ⟨degree r,approximant r,degree_le h,(valid_approximant r).admissible
    ((mass_approximant h).trans (Real.exp_le_exp.mpr
      (le_self_pow₀ (Nat.one_le_cast.mpr (degree_pos r)) (by decide)))),approximation hr⟩

end Hubbard.Paper

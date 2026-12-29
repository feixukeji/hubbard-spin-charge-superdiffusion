module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Taylor approximation and interpolation

For a Banach-valued entire function, the bound on the outer circle controls
the Taylor series on the inner disk by a geometric series. Exactness on
monomials cancels the polynomial part of the interpolation error.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Taylor polynomial at zero, including the term of degree `d`. -/
def taylor (f : ℂ → E) (d : ℕ) (z : ℂ) : E :=
  ∑ q ∈ Finset.range (d+1), (z^q / (q.factorial : ℂ)) • iteratedDeriv q f 0

theorem taylor_interpolation (f : ℂ → E) (N : ℕ) (x c : Fin (N+1) → ℂ) (z : ℂ)
    (hm : ∀ q : ℕ, q ≤ N → ∑ i, c i * x i ^ q = z ^ q) :
    taylor f N z = ∑ i, c i • taylor f N (x i) := by
  simp only [taylor, Finset.smul_sum, smul_smul, ← mul_div_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.sum_smul, ← Finset.sum_div, hm q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]

variable [CompleteSpace E] {f : ℂ → E} {r D M : ℝ}

theorem taylor_hasSum (hf : Differentiable ℂ f) (x : ℂ) :
    HasSum (fun q : ℕ => (x^q / (q.factorial : ℂ)) • iteratedDeriv q f 0) (f x) := by
  simpa only [sub_zero, smul_smul, inv_mul_eq_div] using
    Complex.hasSum_taylorSeries_of_entire hf 0 x

theorem norm_taylor_term_le (hf : Differentiable ℂ f) (hr : 0 < r) (hD : 4 ≤ D)
    (hbound : ∀ z : ℂ, ‖z‖ = D*r → ‖f z‖ ≤ M) (q : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 2*r) :
    ‖(x^q / (q.factorial : ℂ)) • iteratedDeriv q f 0‖ ≤ M * (2/D)^q := by
  have hD' : 0 < D := by linarith
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) (D*r), ‖f z‖ ≤ M :=
    fun z hz => hbound z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q
    (mul_pos hD' hr) hf.diffContOnCl hs
  have hq : 0 < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (2*r)^q / (q.factorial : ℝ) * ((q.factorial : ℝ) * M / (D*r)^q) :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx q) hq.le)
        hc (norm_nonneg _) (by positivity)
    _ = M * (2/D)^q := by
      rw [div_pow, mul_pow, mul_pow]
      field_simp

/-- The error on the closed disk of radius `2*r`, using only the values
on the circle of radius `D*r`. -/
theorem taylor_remainder (hf : Differentiable ℂ f) (hr : 0 < r) (hD : 4 ≤ D) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ = D*r → ‖f z‖ ≤ M) (d : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 2*r) :
    ‖f x - taylor f d x‖ ≤ 2*M*(2/D)^(d+1) := by
  have hD' : 0 < D := by linarith
  have hratio : 2/D ≤ 1/2 := (div_le_iff₀ hD').mpr (by linarith)
  have ht := (hasSum_nat_add_iff' (d+1)).mpr (taylor_hasSum hf x)
  have hg := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (M * (2/D)^(d+1))
  refine (ht.norm_le_of_bounded hg ?_).trans_eq ?_
  · intro i
    refine (norm_taylor_term_le hf hr hD hbound (i+(d+1)) hx).trans ?_
    rw [pow_add, mul_comm ((2/D)^i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio i) (by positivity)
  · ring

/-- Error of a weighted evaluation formula exact on every monomial through
degree `N`. No separation or reality of the nodes is required. -/
theorem interpolation_bound (hf : Differentiable ℂ f) (hr : 0 < r) (hD : 4 ≤ D) (hM : 0 ≤ M)
    (hbound : ∀ w : ℂ, ‖w‖ = D*r → ‖f w‖ ≤ M)
    (N : ℕ) (x c : Fin (N+1) → ℂ) (z : ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 2*r) (hz : ‖z‖ ≤ 2*r)
    (hm : ∀ q : ℕ, q ≤ N → ∑ i, c i * x i ^ q = z ^ q) :
    ‖f z - ∑ i, c i • f (x i)‖ ≤ (1 + ∑ i, ‖c i‖) * (2*M*(2/D)^(N+1)) := by
  have he : f z - ∑ i, c i • f (x i) =
      (f z - taylor f N z) - ∑ i, c i • (f (x i) - taylor f N (x i)) := by
    rw [taylor_interpolation f N x c z hm]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he, add_mul, one_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add (taylor_remainder hf hr hD hM hbound N hz)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (taylor_remainder hf hr hD hM hbound N (hx i)) (norm_nonneg _)

end Hubbard.TraceTaylor

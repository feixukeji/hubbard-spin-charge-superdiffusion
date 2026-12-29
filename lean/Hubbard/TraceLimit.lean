module

public import Hubbard.TraceLimitMoment
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The dyadic Euler limit on the Brownian probability space

The square root of the adjacent mean square bound gives a geometric
bound on successive L² distances. Its tails are themselves summable.
This gives almost sure convergence of the entire sequence and convergence
in L² to the same measurable representative.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
namespace Hubbard.TraceReplica
open TraceBrownian

private theorem geometric_tail {f : ℕ → Ω → ℂ} {A r : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ k, eLpNorm (f k - f (k+1)) 2 prob ≤ ENNReal.ofReal (A * r^k)) :
    ∃ B : ℕ → ℝ≥0∞, (∑' k, B k) ≠ ∞ ∧
      ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (f n - f m) 2 prob < B N := by
  let K := A / (1-r)
  have hK : 0 < K := div_pos hA (sub_pos.mpr hr')
  have hstep (k : ℕ) : K * r^k - K * r^(k+1) = A * r^k := by
    rw [pow_succ, show K = A / (1-r) from rfl]
    field_simp
  have hdiff (n m : ℕ) (hnm : n ≤ m) : 0 ≤ K * r^n - K * r^m :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hnm) hK.le)
  have hpair (n m : ℕ) (hnm : n ≤ m) :
      eLpNorm (f n - f m) 2 prob ≤ ENNReal.ofReal (K * r^n - K * r^m) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [← sub_add_sub_cancel (f n) (f m) (f (m+1))]
      refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add ih (h m)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (hdiff n m hnm) (by positivity), ← hstep, sub_add_sub_cancel]
  refine ⟨fun k => ENNReal.ofReal (K * r^k), ?_, ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hr.le hr').mul_left K)]
    exact ENNReal.ofReal_ne_top
  · intro N n m hn hm
    have hlt (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
        eLpNorm (f i - f j) 2 prob < ENNReal.ofReal (K * r^N) := by
      refine (hpair i j hij).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      exact (sub_lt_self _ (by positivity : 0 < K * r^j)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hi) hK.le)
    rcases le_total n m with hnm | hmn
    · exact hlt n m hn hnm
    · rw [eLpNorm_sub_comm]
      exact hlt m n hm hmn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

/-- A matrix-valued random variable, defined entrywise even on exceptional paths. -/
def solution (ω : Ω) : Matrix ι ι ℂ :=
  Matrix.of fun i j => limUnder atTop (fun k : ℕ => E D V (2^k) ω i j)

@[fun_prop] theorem measurable_solution_entry (i j : ι) :
    Measurable (fun ω => solution D V ω i j) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (k : ℕ) ω => E D V (2^k) ω i j)
    (fun k => (measurable_E D V (2^k)).eval_matrix.stronglyMeasurable)).measurable

@[fun_prop] theorem measurable_solution : Measurable (solution D V) :=
  Measurable.of_eval_matrix _ (measurable_solution_entry D V)

variable [Nonempty ι]

theorem memLp_dyadic_E (k : ℕ) (i j : ι) :
    MemLp (fun ω => E D V (2^k) ω i j) 2 prob :=
  memLp_E D V _ (show 0 < (2:ℕ)^k by positivity) i j

private theorem dyadic_cauchy (i j : ι) :
    ∃ B : ℕ → ℝ≥0∞, (∑' k, B k) ≠ ∞ ∧
      ∀ N n m : ℕ, N ≤ n → N ≤ m →
        eLpNorm ((fun ω => E D V (2^n) ω i j) - (fun ω => E D V (2^m) ω i j)) 2 prob < B N := by
  obtain ⟨C, hC, he⟩ := dyadic_E_error D V
  let r := Real.sqrt (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  refine geometric_tail (f := fun k ω => E D V (2^k) ω i j)
    (Real.sqrt_pos.mpr hC) hr hr' fun k => ?_
  have hm := (memLp_dyadic_E D V k i j).sub (memLp_dyadic_E D V (k+1) i j)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
  simp only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).mpr ?_)
  rw [mul_pow, Real.sq_sqrt hC.le, pow_right_comm r k 2,
    show r^2 = 1 / 2 from Real.sq_sqrt (by norm_num), one_div, inv_pow, ← div_eq_mul_inv]
  exact he k i j

theorem ae_tendsto_solution_entry (i j : ι) :
    ∀ᵐ ω ∂prob, Tendsto (fun k : ℕ => E D V (2^k) ω i j) atTop (𝓝 (solution D V ω i j)) := by
  obtain ⟨B, hB, h⟩ := dyadic_cauchy D V i j
  have ht := Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun k => (memLp_dyadic_E D V k i j).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2) hB h
  filter_upwards [ht] with ω hω
  obtain ⟨z, hz⟩ := hω
  rw [show solution D V ω i j = z from hz.limUnder_eq]
  exact hz

/-- All entries converge on a single event of probability one. -/
theorem ae_tendsto_solution :
    ∀ᵐ ω ∂prob, ∀ i j : ι,
      Tendsto (fun k : ℕ => E D V (2^k) ω i j) atTop (𝓝 (solution D V ω i j)) :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr (ae_tendsto_solution_entry D V i)

theorem tendsto_solution_L2 (i j : ι) :
    Tendsto (fun k : ℕ => eLpNorm (fun ω => E D V (2^k) ω i j - solution D V ω i j) 2 prob)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, h⟩ := dyadic_cauchy D V i j
  exact Lp.cauchy_tendsto_of_tendsto
    (fun k => (memLp_dyadic_E D V k i j).aestronglyMeasurable) (fun ω => solution D V ω i j)
    hB h (ae_tendsto_solution_entry D V i j)

theorem memLp_solution (i j : ι) : MemLp (fun ω => solution D V ω i j) 2 prob :=
  Lp.memLp_of_cauchy_tendsto (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun k => memLp_dyadic_E D V k i j) _ (tendsto_solution_L2 D V i j)

end Hubbard.TraceReplica

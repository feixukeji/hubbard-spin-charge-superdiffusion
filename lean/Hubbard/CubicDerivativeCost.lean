module

public import Hubbard.CubicMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension-free derivative estimates for the cubic recursion

Both the first and second derivative costs are bounds on the sum over
all coordinate choices, including the old distinguished current site.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] {σ M : ℝ} {A : List ι → ℝ}

theorem sq_index_le (n : ℕ) : ((n:ℝ)+1)^2 ≤ 4 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h : (2:ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_succ,pow_succ (2:ℝ) n]
      nlinarith [sq_nonneg ((n:ℝ)-2)]
    · interval_cases n <;> norm_num

theorem factor_derivative (hσ : 0 < σ) (n : ℕ) :
    factor (σ/2) n ≤ (4/σ) * factor σ (n+1) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn : (0:ℝ) < n+1 := by positivity
  rw [factor,factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_pow,pow_succ σ n]
  field_simp
  linarith [sq_index_le n]

def prefixCost (A : List ι → ℝ) (i : ι) (w : List ι) := A (i :: w)

theorem MassBound.sum_derivative (h : MassBound σ A M) (n : ℕ) :
    (∑ i, charge (σ/2) (prefixCost A i) n) ≤ (4/σ) * charge σ A (n+1) := by
  simp only [charge, ← Finset.mul_sum]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor_derivative h.radius n) (rowSum_nonneg h.nonneg (n+1))

theorem MassBound.derivatives (h : MassBound σ A M) :
    ∃ D : ι → ℝ, (∀ i, MassBound (σ/2) (prefixCost A i) (D i)) ∧
      ∑ i, D i ≤ (4/σ) * M := by
  let v (i : ι) := charge (σ/2) (prefixCost A i)
  have hσ := h.radius
  have hp (i : ι) (n : ℕ) : 0 ≤ v i n :=
    charge_nonneg (by positivity) (fun _ => h.nonneg _) n
  have hs := ((summable_nat_add_iff 1).mpr h.summable).mul_left (4/σ)
  have ht : Summable (fun n => ∑ i, v i n) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun i _ => hp i n)) h.sum_derivative hs
  have hi (i : ι) : Summable (v i) :=
    Summable.of_nonneg_of_le (hp i) (fun n =>
      Finset.single_le_sum (fun j _ => hp j n) (Finset.mem_univ i)) ht
  refine ⟨fun i => ∑' n, v i n,fun i => ⟨by positivity,fun _ => h.nonneg _,hi i,le_rfl⟩,?_⟩
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := v) (fun i _ => hi i)]
  refine (ht.tsum_le_tsum h.sum_derivative hs).trans ?_
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl := h.total
  rw [h.summable.tsum_eq_zero_add] at hl
  exact (le_add_of_nonneg_left (h.charge_pos 0)).trans hl

theorem MassBound.first (h : MassBound σ A M) : (∑ i, A [i]) ≤ M/σ := by
  have hs := h.at_order 1
  rw [le_div_iff₀ h.radius, mul_comm]
  simpa [charge,factor,rowSum_succ] using hs

theorem MassBound.second (h : MassBound σ A M) :
    (∑ i, ∑ j, A [i,j]) ≤ 4*M/σ^2 := by
  have hs := h.at_order 2
  have hσ := h.radius
  rw [le_div_iff₀ (by positivity)]
  norm_num [charge,factor,rowSum_succ,Nat.factorial] at hs
  linarith

variable [DecidableEq ι] {a : ι} {f : (ι → ℝ) → ℝ}

theorem CoeffBound.derivatives (h : CoeffBound a σ f M) :
    ∃ D : ι → ℝ, (∀ i, CoeffBound a (σ/2) (partialAt i f) (D i)) ∧
      ∑ i, D i ≤ (4/σ) * M := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  obtain ⟨D,hD,hc⟩ := hA.derivatives
  exact ⟨D,fun i => ⟨partialAt_smooth h.smooth i,h.stationary.partialAt h.smooth i,
    _,hD i,fun w => hg (i::w)⟩,hc⟩

theorem CoeffBound.first (h : CoeffBound a σ f M) :
    ∃ D : ι → ℝ, (∀ i, GridBound a (partialAt i f) (D i)) ∧ ∑ i, D i ≤ M/σ := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  exact ⟨fun i => A [i],fun i => hg [i],hA.first⟩

theorem CoeffBound.second (h : CoeffBound a σ f M) :
    ∃ D : ι → ι → ℝ, (∀ i j, GridBound a (partialAt j (partialAt i f)) (D i j)) ∧
      ∑ i, ∑ j, D i j ≤ 4*M/σ^2 := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  exact ⟨fun i j => A [i,j],fun i j => hg [i,j],hA.second⟩

end Hubbard.Line.Cubic

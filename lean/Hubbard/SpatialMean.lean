module

public import Hubbard.LocalFamily
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Spatial means of translation-invariant correlations

Enlarging a square of pairs of sites by one step adds each displacement in
the centred interval exactly once. The normalized square averages are thus
Cesàro averages of the symmetric partial sums.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset
namespace Hubbard.Line

theorem tendsto_box_atTop : Tendsto box atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  change ∀ᶠ n in atTop, ∀ i ∈ s, i ∈ box n
  rw [eventually_all_finset]
  exact fun i _ => (eventually_ge_atTop i.natAbs).mono fun _ h => box_mono h (mem_box_natAbs i)

variable {E : Type*} [AddCommMonoid E]

theorem spatialMean_increment (f : ℤ → E) (n : ℕ) :
    (∑ i ∈ range n, f ((n:ℤ) - i)) + (∑ j ∈ range (n+1), f ((j:ℤ)-n)) =
      ∑ x ∈ box n, f x := by
  have hplus : (∑ i ∈ range n, f ((n:ℤ) - i)) = ∑ x ∈ Ioc (0:ℤ) n, f x := by
    refine sum_bij (fun i _ => (n:ℤ)-i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [mem_Ioc]
      rw [mem_range] at hi
      omega
    · intro i _ j _ hij
      omega
    · intro x hx
      rw [mem_Ioc] at hx
      exact ⟨((n:ℤ)-x).toNat, mem_range.mpr (by omega), by omega⟩
  have hminus : (∑ j ∈ range (n+1), f ((j:ℤ)-n)) = ∑ x ∈ Icc (-(n:ℤ)) 0, f x := by
    refine sum_bij (fun j _ => (j:ℤ)-n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [mem_Icc]
      rw [mem_range] at hj
      omega
    · intro i _ j _ hij
      omega
    · intro x hx
      rw [mem_Icc] at hx
      exact ⟨(x+n).toNat, mem_range.mpr (by omega), by omega⟩
  have hd : Disjoint (Ioc (0:ℤ) n) (Icc (-(n:ℤ)) 0) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rw [mem_Ioc] at hi
    rw [mem_Icc] at hj
    omega
  have he : Ioc (0:ℤ) n ∪ Icc (-(n:ℤ)) 0 = box n := by
    ext i
    rw [mem_union, mem_Ioc, mem_Icc, mem_box]
    omega
  rw [hplus, hminus, ← sum_union hd, he]

theorem spatialMean_sum (f : ℤ → E) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f ((j:ℤ) - i)) =
      ∑ k ∈ range n, ∑ x ∈ box k, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun k => ∑ x ∈ box k, f x),
      ← spatialMean_increment f n, ← ih]
    simp_rw [sum_range_succ (fun j => f ((j:ℤ) - _))]
    rw [sum_add_distrib, add_assoc]

/-- Vector-valued version for absolutely summable displacement kernels. -/
theorem spatialMean_smul_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℤ → V} (hf : Summable f) :
    Tendsto (fun n : ℕ => ((n:ℝ)⁻¹) • ∑ i ∈ range n, ∑ j ∈ range n, f ((j:ℤ)-i))
      atTop (𝓝 (∑' x, f x)) := by
  have h : Tendsto (fun k => ∑ x ∈ box k, f x) atTop (𝓝 (∑' x, f x)) :=
    hf.hasSum.comp tendsto_box_atTop
  simpa only [spatialMean_sum] using h.cesaro_smul

/-- The zero-momentum inner product as a normalized limit of finite sums. -/
theorem spatialMean_limit {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ∑ j ∈ range n, f ((j:ℤ) - i)) / (n:ℂ))
      atTop (𝓝 (∑' x, f x)) := by
  refine (spatialMean_smul_limit hf).congr fun n => ?_
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

end Hubbard.Line

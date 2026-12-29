module

public import Hubbard.TraceSpectral
public import Mathlib.Probability.IdentDistrib

/-!
# Two consecutive halves of a Brownian grid

Cut the independent array in time order. Each half has the law of a
whole grid of the same length with all three coordinates divided by
the real square root of two. No samples outside `[0,1]` are used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Hubbard.TraceSystem.Split
open TraceBrownian

/-- The two consecutive blocks of a finite array. -/
def halves {α : Type*} (N : ℕ) (x : Fin (N+N) → α) : (Fin N → α) × (Fin N → α) :=
  (fun i => x (Fin.castAdd N i), fun i => x (Fin.natAdd N i))

theorem halves_hasLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {N : ℕ}
    {Y : Fin (N+N) → α → β} (hi : iIndepFun Y μ) (hy : ∀ i, HasLaw (Y i) ν μ) :
    HasLaw (fun ω => halves N (fun i => Y i ω))
      ((Measure.pi fun _ : Fin N => ν).prod (Measure.pi fun _ : Fin N => ν)) μ := by
  have h : HasLaw (fun ω (j : Fin N ⊕ Fin N) => Y (finSumFinEquiv j) ω)
      (Measure.pi fun _ : Fin N ⊕ Fin N => ν) μ :=
    (hi.precomp finSumFinEquiv.injective).hasLaw_pi (fun j => hy (finSumFinEquiv j))
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N => ν)).hasLaw.comp h

abbrev Grid (N : ℕ) := Fin N → Fin 3 → ℝ

def scaled (N : ℕ) (ω : Ω) : Grid N := fun i a => inc N i ω a / Real.sqrt 2

@[fun_prop] theorem measurable_scaled (N : ℕ) : Measurable (scaled N) := by
  unfold scaled
  fun_prop

private theorem scaled_coord_law (N : ℕ) (i : Fin N) (a : Fin 3) :
    HasLaw (fun ω => scaled N ω i a) (gaussianReal 0 (1 / ((N+N : ℕ) : ℝ≥0))) prob := by
  have hs : NNReal.mk ((Real.sqrt 2)^2) (sq_nonneg _) = 2 := by
    apply NNReal.coe_injective
    change (Real.sqrt 2)^2 = ((2 : ℝ≥0) : ℝ)
    norm_num
  have h := gaussianReal_div_const (Δ_hasLaw N a i) (Real.sqrt 2)
  rw [zero_div, hs, ← div_mul_eq_div_div, mul_two, ← Nat.cast_add] at h
  exact h

theorem scaled_hasLaw (N : ℕ) :
    HasLaw (scaled N) (Measure.pi fun _ : Fin N => noiseLaw (N+N)) prob := by
  have hi : iIndepFun (fun i ω => scaled N ω i) prob :=
    (iIndepFun_inc N).comp (fun _ x a => x a / Real.sqrt 2) (fun _ => by fun_prop)
  refine hi.hasLaw_pi fun i => ?_
  have ha : iIndepFun (fun a => Δ N a i) prob :=
    (iIndepFun_Δ N).precomp (g := fun a => (a,i)) (fun _ _ h => (Prod.mk.inj h).1)
  have hb : iIndepFun (fun a ω => scaled N ω i a) prob :=
    ha.comp (fun _ x => x / Real.sqrt 2) (fun _ => by fun_prop)
  exact hb.hasLaw_pi (scaled_coord_law N i)

/-- Joint law of the two blocks, including every coordinate and time. -/
theorem grid_law (N : ℕ) :
    IdentDistrib (fun ω => halves N (fun i => inc (N+N) i ω))
      (fun ω : Ω × Ω => (scaled N ω.1, scaled N ω.2)) prob (prob.prod prob) := by
  have hp := (scaled_hasLaw N).measurePreserving (measurable_scaled N)
  exact (halves_hasLaw (N := N) (iIndepFun_inc (N+N)) (inc_hasLaw (N+N))).identDistrib
    (hp.prod hp).hasLaw

/-- The endpoint can be included in any observable of the increment array. -/
theorem sum_inc (N : ℕ) (hN : 0 < N) (a : Fin 3) (ω : Ω) :
    ∑ i, inc N i ω a = B a 1 ω - B a 0 ω := by
  let f := fun j : ℕ => B a ((j : ℝ≥0) / N) ω
  calc
    _ = ∑ i : Fin N, (f (i.val+1) - f i.val) := by simp [inc, Δ, f]
    _ = f N - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), Finset.sum_range_sub]
    _ = _ := by simp [f, div_self (by positivity : (N : ℝ≥0) ≠ 0)]

end Hubbard.TraceSystem.Split

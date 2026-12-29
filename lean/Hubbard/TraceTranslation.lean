module

public import Hubbard.TraceBrownian
public import Hubbard.TraceIndependent
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Translation of the finite Brownian increment grid

Translating the last coordinate of every increment by `a/N` multiplies
the grid law by the density `exp (a * endpoint - a²/2)`. The proof
first changes measure on one Gaussian coordinate, then takes products
over directions and time intervals.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
namespace Hubbard.TraceBrownian

def gridLaw (N : ℕ) : Measure (Fin N → Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin N => noiseLaw N)

instance gridLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (gridLaw N) := by
  unfold gridLaw
  infer_instance

def endpoint (N : ℕ) (x : Fin N → Fin 3 → ℝ) : ℝ := ∑ i, x i 2

def translateGrid (N : ℕ) (a : ℝ) (x : Fin N → Fin 3 → ℝ) (i : Fin N) (j : Fin 3) : ℝ :=
  x i j + if j = 2 then a / N else 0

@[fun_prop] theorem measurable_endpoint (N : ℕ) : Measurable (endpoint N) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply 2).comp (measurable_pi_apply i)

@[fun_prop] theorem measurable_translateGrid (N : ℕ) (a : ℝ) :
    Measurable (translateGrid N a) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h : Measurable (fun x : Fin N → Fin 3 → ℝ => x i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact h.add measurable_const

theorem endpoint_translateGrid (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (x : Fin N → Fin 3 → ℝ) :
    endpoint N (translateGrid N a x) = endpoint N x + a := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [endpoint, translateGrid, ite_true, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn]

theorem endpoint_inc (N : ℕ) (hN : 1 ≤ N) (ω : Ω) :
    endpoint N (fun i => inc N i ω) = B 2 1 ω - B 2 0 ω := by
  let b := fun j : ℕ => B 2 ((j:ℝ≥0) / N) ω
  calc
    _ = ∑ i : Fin N, (b (i.val+1) - b i.val) := by simp [endpoint, b, inc, Δ]
    _ = b N - b 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => b (j+1) - b j), sum_range_sub]
    _ = _ := by simp [b, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN) : (N:ℝ≥0) ≠ 0)]

theorem endpoint_hasLaw (N : ℕ) (hN : 1 ≤ N) :
    HasLaw (endpoint N) (gaussianReal 0 1) (gridLaw N) := by
  have h : HasLaw (fun ω => endpoint N (fun i => inc N i ω)) (gaussianReal 0 1) prob := by
    refine ((isPreBrownianReal_B 2).hasLaw_eval 1).congr ?_
    filter_upwards [B_zero_ae 2] with ω hω
    rw [endpoint_inc N hN, hω, sub_zero]
  refine ⟨(measurable_endpoint N).aemeasurable, ?_⟩
  rw [gridLaw, ← (inc_joint_law N).map_eq, Measure.map_map (measurable_endpoint N)
    (measurable_pi_iff.mpr (measurable_inc N))]
  exact h.map_eq

namespace Translation

/-- Coordinate changes of a finite product have the product of their densities. -/
theorem map_pi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (F : ι → α → α) (w : ι → α → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) (hw : ∀ i, Measurable (w i))
    (h : ∀ i, μ.map (F i) = μ.withDensity (w i)) :
    (Measure.pi (fun _ : ι => μ)).map (fun x i => F i (x i)) =
      (Measure.pi (fun _ : ι => μ)).withDensity (fun x => ∏ i, w i (x i)) := by
  classical
  rw [Measure.pi_map_pi (f := F) (fun i => (hF i).aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  let Y := fun i => (s i).indicator (w i)
  have hY (i : ι) : Measurable (Y i) := (hw i).indicator (hs i)
  have hind : iIndepFun (fun i (x : ι → α) => Y i (x i)) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := Y) (μ := fun _ : ι => μ) fun i => (hY i).aemeasurable
  have he : (Set.univ.pi s).indicator (fun x => ∏ i, w i (x i)) =
      fun x : ι → α => ∏ i, Y i (x i) := by
    funext x
    simp only [Y, Set.indicator_apply, Set.mem_univ_pi, prod_ite_zero, mem_univ, forall_const]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    he, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
      (fun i => (hY i).comp (measurable_pi_apply i))]
  refine prod_congr rfl fun i _ => ?_
  rw [h, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hY i)

theorem gaussian_shift (N : ℕ) (hN : 1 ≤ N) (a : ℝ) :
    (gaussianReal 0 (1 / (N:ℝ≥0))).map (fun y => y + a / N) =
      (gaussianReal 0 (1 / (N:ℝ≥0))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (a*y - a^2 / (2*N)))) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hv : 1 / (N:ℝ≥0) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  have he (y : ℝ) : gaussianPDFReal (a/N) (1 / (N:ℝ≥0)) y =
      gaussianPDFReal 0 (1 / (N:ℝ≥0)) y * Real.exp (a*y - a^2 / (2*N)) := by
    rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero 0 hv, ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, he, ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]

theorem noise_shift (N : ℕ) (hN : 1 ≤ N) (a : ℝ) :
    (noiseLaw N).map (fun x j => x j + if j = 2 then a/N else 0) =
      (noiseLaw N).withDensity
        (fun x => ENNReal.ofReal (Real.exp (a*x 2 - a^2 / (2*N)))) := by
  let F := fun (j : Fin 3) (y : ℝ) => y + if j = 2 then a / N else 0
  let w := fun (j : Fin 3) (y : ℝ) =>
    if j = 2 then ENNReal.ofReal (Real.exp (a*y - a^2 / (2*N))) else 1
  have hw (j : Fin 3) : Measurable (w j) := by
    by_cases hj : j = 2 <;> simp only [w, hj, ↓reduceIte] <;> fun_prop
  have h (j : Fin 3) : (gaussianReal 0 (1 / (N:ℝ≥0))).map (F j) =
      (gaussianReal 0 (1 / (N:ℝ≥0))).withDensity (w j) := by
    by_cases hj : j = 2
    · simpa only [F, w, ite_eq_left hj] using gaussian_shift N hN a
    · simp [F, w, hj, withDensity_const]
  refine (map_pi_withDensity _ F w (fun _ => measurable_id.add measurable_const) hw h).trans ?_
  unfold noiseLaw
  congr 1
  funext x
  simp [w]

end Translation

/-- Translation of the grid law, with density depending only on the endpoint. -/
theorem map_translateGrid (N : ℕ) (hN : 1 ≤ N) (a : ℝ) :
    (gridLaw N).map (translateGrid N a) =
      (gridLaw N).withDensity
        (fun x => ENNReal.ofReal (Real.exp (a * endpoint N x - a^2 / 2))) := by
  let F := fun (_ : Fin N) (x : Fin 3 → ℝ) (j : Fin 3) => x j + if j = 2 then a / N else 0
  let w := fun (_ : Fin N) (x : Fin 3 → ℝ) =>
    ENNReal.ofReal (Real.exp (a*x 2 - a^2 / (2*N)))
  have hf (i : Fin N) : Measurable (F i) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add measurable_const
  have hw (i : Fin N) : Measurable (w i) := by unfold w; fun_prop
  refine (Translation.map_pi_withDensity (noiseLaw N) F w hf hw
    (fun _ => Translation.noise_shift N hN a)).trans ?_
  unfold gridLaw
  congr 1
  funext x
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have he : ∑ i, (a*x i 2 - a^2 / (2*N)) = a * endpoint N x - a^2 / 2 := by
    rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, endpoint]
    congr 1
    field_simp
  rw [← he, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- Change of variables for an arbitrary measurable real observable. -/
theorem integral_translateGrid (N : ℕ) (hN : 1 ≤ N) (a : ℝ)
    (f : (Fin N → Fin 3 → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f (translateGrid N a x) ∂gridLaw N) =
      ∫ x, Real.exp (a * endpoint N x - a^2 / 2) * f x ∂gridLaw N := by
  rw [← integral_map (measurable_translateGrid N a).aemeasurable hf.aestronglyMeasurable,
    map_translateGrid N hN a, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem integral_endpoint_mul_translateGrid (N : ℕ) (hN : 1 ≤ N) (a : ℝ)
    (g : (Fin N → Fin 3 → ℝ) → ℝ) (hg : Measurable g) :
    (∫ x, endpoint N x * g (translateGrid N a x) ∂gridLaw N) =
      ∫ x, (endpoint N x - a) * Real.exp (a * endpoint N x - a^2 / 2) * g x ∂gridLaw N := by
  have h := integral_translateGrid N hN a (fun x => (endpoint N x - a) * g x)
    (((measurable_endpoint N).sub measurable_const).mul hg)
  simp only [endpoint_translateGrid N hN, add_sub_cancel_right] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  ring

end Hubbard.TraceBrownian

module

public import Hubbard.TraceLimit
public import Hubbard.TraceHigh
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Joint moments of the dyadic Brownian solution

Doubling the replica family with its entrywise conjugate gives the
second moment of the whole product on each mesh. Its convergence gives
uniform integrability, so Vitali's theorem passes the replica formula
to the almost sure limit. The same formula yields all even moments of
each solution entry.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset NormedSpace
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

/-- On sets of measure at most `δ`, the restricted L¹ norm is at most
the common L² bound times `√δ`. -/
private theorem uniformIntegrable_of_sq {f : ℕ → Ω → ℂ} {C : ℝ}
    (hf : ∀ n, Integrable (f n) prob)
    (hs : ∀ n, Integrable (fun ω => ‖f n ω‖^2) prob)
    (hc : ∀ n, (∫ ω, ‖f n ω‖^2 ∂prob) ≤ C) :
    UniformIntegrable f 1 prob := by
  let B := ENNReal.ofReal (Real.sqrt C)
  have hB : B ≠ ∞ := ENNReal.ofReal_ne_top
  have hb (n) : eLpNorm (f n) 2 prob ≤ B := by
    have hm := (memLp_two_iff_integrable_sq_norm (hf n).aestronglyMeasurable).mpr (hs n)
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hc n))
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨?_,(iSup_le fun n => (eLpNorm_le_eLpNorm_of_exponent_le hp).trans
    (hb n)).trans_lt hB.lt_top⟩
  have ht : Tendsto (fun δ : ℝ≥0∞ => B * δ ^ (1/2:ℝ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ≥0∞ => B * δ ^ (1/2:ℝ)) :=
      (ENNReal.continuous_const_mul hB).comp ENNReal.continuous_rpow_const
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),mul_zero] using
      h.tendsto 0
  unfold UnifIntegrable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    fun δ => iSup_le fun n => iSup_le fun s => iSup_le fun hsδ => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    ((hf n).aestronglyMeasurable.mono_measure (Measure.restrict_le_self (s := s)))
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1:ℝ)/1 - 1/2 = 1/2 by norm_num] at h
  exact h.trans (mul_le_mul ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n))
    (ENNReal.rpow_le_rpow hsδ (by norm_num)) bot_le bot_le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

section Joint
variable {k : ℕ} (D : Fin k → Matrix ι ι ℂ) (V : Fin k → Fin 3 → Matrix ι ι ℂ)
  (a b : Fin k → ι)

theorem ae_tendsto_prod_solution :
    ∀ᵐ ω ∂prob, Tendsto (fun n : ℕ => ∏ i, E (D i) (V i) (2^n) ω (a i) (b i))
      atTop (𝓝 (∏ i, solution (D i) (V i) ω (a i) (b i))) := by
  have ht := ae_all_iff.mpr fun i => ae_tendsto_solution_entry (D i) (V i) (a i) (b i)
  filter_upwards [ht] with ω hω
  exact tendsto_finsetProd univ fun i _ => hω i

/-- The conjugate copy is taken in the same matrix order and on the
same Brownian path, so the doubled product is the squared modulus. -/
theorem uniformIntegrable_dyadic_prod_E :
    UniformIntegrable (fun (n : ℕ) ω => ∏ i, E (D i) (V i) (2^n) ω (a i) (b i))
      1 prob := by
  let D' := Fin.append D (fun i => (D i).map conj)
  let V' := Fin.append V (fun i l => (V i l).map conj)
  let a' := Fin.append a a
  let b' := Fin.append b b
  let f := fun (N : ℕ) ω => ∏ i, E (D i) (V i) N ω (a i) (b i)
  have he (N : ℕ) (ω : Ω) :
      (∏ i, E (D' i) (V' i) N ω (a' i) (b' i)) = ((‖f N ω‖^2 : ℝ) : ℂ) := by
    rw [Fin.prod_univ_add]
    simp only [D',V',a',b',Fin.append_left,Fin.append_right,E_conj]
    rw [← map_prod,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hs (N : ℕ) : Integrable (fun ω => ‖f N ω‖^2) prob := by
    have hi := integrable_prod_E D' V' N a' b'
    simp_rw [he] at hi
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hi.re
  have ht := tendsto_integral_prod_E D' V' a' b'
  simp_rw [he,integral_complex_ofReal] at ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,Complex.ofReal_re] at hr
  obtain ⟨C,hC⟩ := hr.bddAbove_range
  exact uniformIntegrable_of_sq (C := C) (fun n => integrable_prod_E D V (2^n) a b)
    (fun n => hs (2^n)) (fun n => hC (Set.mem_range_self (2^n)))

theorem integrable_prod_solution :
    Integrable (fun ω => ∏ i, solution (D i) (V i) ω (a i) (b i)) prob :=
  (uniformIntegrable_dyadic_prod_E D V a b).integrable_of_ae_tendsto
    (ae_tendsto_prod_solution D V a b)

theorem tendsto_prod_solution_L1 :
    Tendsto (fun n : ℕ => eLpNorm
      ((fun ω => ∏ i, E (D i) (V i) (2^n) ω (a i) (b i)) -
       (fun ω => ∏ i, solution (D i) (V i) ω (a i) (b i))) 1 prob) atTop (𝓝 0) := by
  have hu := uniformIntegrable_dyadic_prod_E D V a b
  have ht := ae_tendsto_prod_solution D V a b
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hu.aestronglyMeasurable (hu.memLp_of_ae_tendsto ht) hu.unifIntegrable ht

theorem integral_prod_solution :
    (∫ ω, ∏ i, solution (D i) (V i) ω (a i) (b i) ∂prob) = exp (gen D V) a b := by
  have h := tendsto_integral_of_L1' _ (Eventually.of_forall fun n =>
    integrable_prod_E D V (2^n) a b) (tendsto_prod_solution_L1 D V a b)
  exact tendsto_nhds_unique h ((tendsto_integral_prod_E D V a b).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)))

end Joint

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (a b : ι) (m : ℕ)

/-- The identification of the two limits only requires equality almost
everywhere; no choice of representative on exceptional paths is needed. -/
theorem prod_high_solution_ae :
    (fun ω => ∏ i, solution (highD D m i) (highV V m i) ω a b) =ᵐ[prob]
      (fun ω => ((‖solution D V ω a b‖^(2*m) : ℝ) : ℂ)) := by
  filter_upwards [ae_tendsto_prod_solution (highD D m) (highV V m) (fun _ => a) (fun _ => b),
    ae_tendsto_solution_entry D V a b] with ω hp he
  simp_rw [prod_high_E] at hp
  exact tendsto_nhds_unique hp (he.norm.pow (2*m)).ofReal

theorem integrable_norm_solution_pow :
    Integrable (fun ω => ‖solution D V ω a b‖^(2*m)) prob := by
  have hi := (integrable_prod_solution (highD D m) (highV V m) (fun _ => a) (fun _ => b)).congr
    (prod_high_solution_ae D V a b m)
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hi.re

theorem integral_norm_solution_pow_eq :
    (∫ ω, ‖solution D V ω a b‖^(2*m) ∂prob) =
      limUnder atTop (fun N : ℕ => ∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob) := by
  have h := integral_prod_solution (highD D m) (highV V m) (fun _ => a) (fun _ => b)
  rw [integral_congr_ae (prod_high_solution_ae D V a b m),integral_complex_ofReal] at h
  rw [(tendsto_integral_norm_E_pow_exp D V a b m).limUnder_eq,← h,Complex.ofReal_re]

theorem integral_norm_solution_pow_le (R : ℝ) (hR : 0 ≤ R)
    (hD : ‖D‖ ≤ R^2) (hV : ∀ i, ‖V i‖ ≤ R) :
    (∫ ω, ‖solution D V ω a b‖^(2*m) ∂prob) ≤ Real.exp (8 * ((m:ℝ)+1)^2 * R^2) := by
  rw [integral_norm_solution_pow_eq]
  exact limUnder_integral_norm_E_pow_le D V a b m R hR hD hV

theorem memLp_solution_even :
    MemLp (fun ω => solution D V ω a b) (↑(2*m) : ℝ≥0∞) prob := by
  have hm := (measurable_solution_entry D V a b).aestronglyMeasurable (μ := prob)
  by_cases h : 2*m = 0
  · rw [h,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact hm
  rw [← integrable_norm_rpow_iff hm (Nat.cast_ne_zero.mpr h) (by finiteness)]
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using
    integrable_norm_solution_pow D V a b m

theorem memLp_solution_two_mul :
    MemLp (fun ω => solution D V ω a b) (2 * (m:ℝ≥0∞)) prob := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using memLp_solution_even D V a b m

end Hubbard.TraceReplica

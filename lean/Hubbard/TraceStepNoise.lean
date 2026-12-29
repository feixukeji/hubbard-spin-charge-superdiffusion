module

public import Hubbard.TraceIndependent
public import Hubbard.RingGaussianLaw
public import Mathlib.Probability.Independence.Integration

/-!
# Moments of the linear part of a Gaussian Euler step

All the moments are finite. Scaling reduces them to the unit noise law;
reflection kills odd moments, and the second moment is the bilinear
contraction of the two complex coefficient vectors.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
namespace Hubbard.TraceBrownian

def affine (a d : ℂ) (v : Fin 3 → ℂ) (N : ℕ) (x : Fin 3 → ℝ) : ℂ :=
  a + (N:ℂ)⁻¹ * d + ∑ l, (x l : ℂ) * v l

@[fun_prop] theorem measurable_affine (a d : ℂ) (v : Fin 3 → ℂ) (N : ℕ) :
    Measurable (affine a d v N) := by
  unfold affine
  fun_prop

namespace Step

def linear (v : Fin 3 → ℂ) (x : Fin 3 → ℝ) : ℂ := ∑ l, (x l : ℂ) * v l

theorem coord_law (N : ℕ) (l : Fin 3) :
    HasLaw (fun x : Fin 3 → ℝ => x l) (gaussianReal 0 (1 / (N : ℝ≥0))) (noiseLaw N) :=
  (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 (1 / (N : ℝ≥0))) l).hasLaw

theorem coord_memLp (N : ℕ) (l : Fin 3) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun x : Fin 3 → ℝ => x l) p (noiseLaw N) :=
  (coord_law N l).memLp (memLp_id_gaussianReal' p hp)

theorem linear_memLp (N : ℕ) (v : Fin 3 → ℂ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (linear v) p (noiseLaw N) := by
  unfold linear
  exact memLp_finsetSum _ fun l _ => ((coord_memLp N l p hp).ofReal (K := ℂ)).mul_const _

variable {k : ℕ}

theorem integrable_prod (N : ℕ) (s : Finset (Fin k)) (f : Fin k → (Fin 3 → ℝ) → ℂ)
    (hf : ∀ i, MemLp (f i) s.card (noiseLaw N)) :
    Integrable (fun x => ∏ i ∈ s, f i x) (noiseLaw N) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := MemLp.fun_prod (f := f) (s := s) (p := fun _ => (s.card : ℝ≥0∞))
    (fun i _ => hf i)
  have hc : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc (by finiteness), inv_one] at h
  exact memLp_one_iff_integrable.mp h

theorem integrable_linear_prod (N : ℕ) (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k)) :
    Integrable (fun x => ∏ i ∈ s, linear (v i) x) (noiseLaw N) :=
  integrable_prod N s _ fun i => linear_memLp N (v i) _ (by finiteness)

private theorem unit_coord (l : Fin 3) :
    HasLaw (fun x : Fin 3 → ℝ => x l) (gaussianReal 0 1) (noiseLaw 1) := by
  simpa using coord_law 1 l

private theorem coord_mean (l : Fin 3) :
    (∫ x, x l ∂noiseLaw 1) = 0 := by
  rw [(unit_coord l).integral_eq, integral_id_gaussianReal]

private theorem coord_pair (l m : Fin 3) :
    (∫ x, x l * x m ∂noiseLaw 1) = if l = m then 1 else 0 := by
  by_cases h : l = m
  · subst m
    have h2 := (unit_coord l).integral_comp (f := fun y : ℝ => y^2) (by fun_prop)
    have hm : (∫ y : ℝ, y^2 ∂gaussianReal 0 1) = 1 := by
      simpa [Line.Gaussian.standardMoment, Line.Gaussian.pairing] using
        Line.Gaussian.standardMoment_even 1
    simpa only [Function.comp_apply, sq, ↓reduceIte] using h2.trans hm
  · have hi : iIndepFun (fun l (x : Fin 3 → ℝ) => x l) (noiseLaw 1) :=
      iIndepFun_pi (μ := fun _ : Fin 3 => gaussianReal 0 (1 / ((1:ℕ) : ℝ≥0)))
        (X := fun _ => id) fun _ => aemeasurable_id
    rw [(hi.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply l).aestronglyMeasurable (measurable_pi_apply m).aestronglyMeasurable,
      coord_mean, zero_mul, ite_eq_right h]

theorem linear_pair (u v : Fin 3 → ℂ) :
    (∫ x, linear u x * linear v x ∂noiseLaw 1) = ∑ l, u l * v l := by
  let f := fun (l m : Fin 3) (x : Fin 3 → ℝ) => ((x l * x m : ℝ) : ℂ) * (u l * v m)
  have hi (l m : Fin 3) : Integrable (f l m) (noiseLaw 1) := by
    have h : MemLp (fun x : Fin 3 → ℝ => x l * x m) 1 (noiseLaw 1) :=
      (coord_memLp 1 l 2 (by finiteness)).fun_mul (coord_memLp 1 m 2 (by finiteness))
    exact (memLp_one_iff_integrable.mp (h.ofReal (K := ℂ))).mul_const _
  have he (x : Fin 3 → ℝ) : linear u x * linear v x = ∑ l, ∑ m, f l m x := by
    rw [linear, linear, sum_mul]
    simp only [mul_sum, f, Complex.ofReal_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun m _ => hi l m)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun m _ => hi l m)]
  simp only [f, integral_mul_const, integral_complex_ofReal, coord_pair]
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · simp
  · intro m _ hml
    simp [Ne.symm hml]

def moment (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k)) : ℂ :=
  ∫ x, ∏ i ∈ s, linear (v i) x ∂noiseLaw 1

@[simp] theorem moment_empty (v : Fin k → Fin 3 → ℂ) : moment v ∅ = 1 := by
  simp [moment]

theorem moment_pair (v : Fin k → Fin 3 → ℂ) {i j : Fin k} (hij : i ≠ j) :
    moment v {i,j} = ∑ l, v i l * v j l := by
  simp only [moment, prod_pair hij, linear_pair]

private theorem scale_law (N : ℕ) (h : ℝ) (hh : h^2 = 1 / (N:ℝ)) :
    HasLaw (fun (x : Fin 3 → ℝ) l => h * x l) (noiseLaw N) (noiseLaw 1) := by
  refine ⟨(measurable_pi_iff.mpr fun l =>
    measurable_const.mul (measurable_pi_apply l)).aemeasurable, ?_⟩
  have he : NNReal.mk (h^2) (sq_nonneg _) = 1 / (N:ℝ≥0) := by
    apply NNReal.eq
    simpa using hh
  unfold noiseLaw
  rw [Measure.pi_map_pi (f := fun _ x => h * x) (by fun_prop)]
  simp [gaussianReal_map_const_mul, he]

theorem scaled_moment (N : ℕ) (h : ℝ) (hh : h^2 = 1 / (N:ℝ))
    (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k)) :
    (∫ x, ∏ i ∈ s, linear (v i) x ∂noiseLaw N) = (h:ℂ)^s.card * moment v s := by
  rw [← (scale_law N h hh).integral_comp (integrable_linear_prod N v s).aestronglyMeasurable]
  have he (x : Fin 3 → ℝ) (i : Fin k) :
      linear (v i) (fun l => h * x l) = (h:ℂ) * linear (v i) x := by
    simp only [linear, Complex.ofReal_mul, mul_assoc, mul_sum]
  simp only [Function.comp_apply, he, prod_mul_distrib, prod_const, integral_const_mul, moment]

theorem moment_odd (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k)) (hs : Odd s.card) :
    moment v s = 0 := by
  have h := scaled_moment 1 (-1) (by norm_num) v s
  rw [Complex.ofReal_neg, Complex.ofReal_one, hs.neg_pow, one_pow, neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h.symm

end Step

variable {k : ℕ}

theorem integrable_affine_prod (a d : Fin k → ℂ) (v : Fin k → Fin 3 → ℂ) (N : ℕ) :
    Integrable (fun x => ∏ i, affine (a i) (d i) (v i) N x) (noiseLaw N) := by
  apply Step.integrable_prod
  intro i
  exact (memLp_const _).add (Step.linear_memLp N (v i) _ (by finiteness))

end Hubbard.TraceBrownian

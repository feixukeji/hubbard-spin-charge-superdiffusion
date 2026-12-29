module

public import Hubbard.TraceQuadraticLog
public import Hubbard.SphereRow
public import Hubbard.TraceLpCurve

/-!
# Conditional drift and noise of a fresh Brownian increment

The first variable carries the initial condition and the second carries
an independent Brownian path. The scale `a` is the square root of the
length of the added interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace Hubbard.Sphere
open TraceBrownian

def inner3 (x y : Direction) := ∑ i, x i * y i
def linear (v : Direction) (ω : Ω) := ∑ i, v i * W i 1 ω
abbrev joint := prob.prod prob
abbrev Size := Set.Ioc (0:ℝ) 1

theorem W_mem (i : Fin 3) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (W i 1) p prob :=
  ((isBrownianReal_W i).toIsPreBrownianReal.hasLaw_eval 1).memLp (memLp_id_gaussianReal' p hp)

theorem W_mean (i : Fin 3) : (∫ ω, W i 1 ω ∂prob) = 0 := by
  rw [((isBrownianReal_W i).toIsPreBrownianReal.hasLaw_eval 1).integral_eq,integral_id_gaussianReal]

theorem W_pair (i j : Fin 3) :
    (∫ ω, W i 1 ω * W j 1 ω ∂prob) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    have ht := ((isBrownianReal_W i).toIsPreBrownianReal.hasLaw_eval 1).integral_comp
      (f := fun x : ℝ => x^2) (by fun_prop)
    have hh : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
      simpa [Line.Gaussian.standardMoment, Line.Gaussian.pairing] using
        Line.Gaussian.standardMoment_even 1
    simpa only [Function.comp_def, sq,ite_true] using ht.trans hh
  have hi : iIndepFun (fun i => W i 1) prob :=
    iIndepFun_W.comp (fun _ x => x 1) fun _ => measurable_pi_apply _
  rw [(hi.indepFun h).integral_fun_mul_eq_mul_integral (measurable_W i 1).aestronglyMeasurable
    (measurable_W j 1).aestronglyMeasurable,W_mean,zero_mul,ite_eq_right h]

theorem linear_mean (x : Direction) : (∫ ω, linear x ω ∂prob) = 0 := by
  unfold linear
  rw [integral_finsetSum _ (fun i _ =>
    ((W_mem i 1 (by finiteness)).integrable le_rfl).const_mul _)]
  simp [integral_const_mul,W_mean]

theorem linear_mem (x : Direction) : MemLp (linear x) 2 prob :=
  memLp_finsetSum _ fun i _ => (W_mem i 2 (by finiteness)).const_mul _

theorem linear_pair (x y : Direction) :
    (∫ ω, linear x ω * linear y ω ∂prob) = inner3 x y := by
  have h (i j : Fin 3) := (W_mem i 2 (by finiteness)).integrable_mul (W_mem j 2 (by finiteness))
  have he (ω) : linear x ω * linear y ω = ∑ i, ∑ j, x i * y j * (W i 1 ω * W j 1 ω) := by
    rw [linear,linear,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  have hi (i j : Fin 3) : Integrable (fun ω => x i * y j * (W i 1 ω * W j 1 ω)) prob :=
    (h i j).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp [integral_const_mul,W_pair]

variable {J : Type*}

def Increment (a : J → Size) (F : J → Ω × Ω → ℝ)
    (x : J → Ω → ℝ) (v : J → Ω → Direction) (b : J → Ω → ℝ) : Prop :=
  ∃ Q, Quadratic joint (fun i => (a i).val) F (fun i w => x i w.1)
    (fun i w => linear (v i w.1) w.2) Q ∧
    ∀ i, ∀ᵐ ω ∂prob, (∫ η, Q i (ω,η) ∂prob) = b i ω

namespace Increment
variable {a : J → Size} {F G : J → Ω × Ω → ℝ}
  {x y b d : J → Ω → ℝ} {u v : J → Ω → Direction}

theorem size (a : J → Size) (i : J) : |(a i).val| ≤ 1 := by
  rw [abs_of_pos (a i).2.1]; exact (a i).2.2

theorem fixed (h : AllMoments prob x) :
    Increment a (fun i w => x i w.1) x (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0,?_,fun _ => ae_of_all _ fun _ => by simp⟩
  simp only [linear,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  exact Quadratic.fixed h.fst

theorem const (c : ℝ) : Increment a (fun _ _ => c) (fun _ _ => c) (fun _ _ => 0)
    (fun _ _ => 0) := fixed (AllMoments.const c)

theorem congr (h : Increment a F x u b) (hF : ∀ i, F i =ᵐ[joint] G i)
    (hx : ∀ i, x i =ᵐ[prob] y i) (hu : ∀ i, u i =ᵐ[prob] v i) (hb : ∀ i, b i =ᵐ[prob] d i) :
    Increment a G y v d := by
  obtain ⟨Q,h,hQ⟩ := h
  refine ⟨Q,h.congr hF (fun i => (measurePreserving_fst (ν := prob)).quasiMeasurePreserving.ae
    (hx i)) (fun i => ?_) (fun _ => EventuallyEq.rfl),fun i => ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := prob)).ae (hu i)] with w hw
    exact congrArg (fun z => linear z w.2) hw
  · filter_upwards [hQ i,hb i] with w hw he
    exact hw.trans he

theorem add (h : Increment a F x u b) (g : Increment a G y v d) :
    Increment a (fun i w => F i w + G i w) (fun i w => x i w + y i w)
      (fun i w => u i w + v i w) (fun i w => b i w + d i w) := by
  obtain ⟨Q,h,hQ⟩ := h
  obtain ⟨R,g,hR⟩ := g
  refine ⟨fun i w => Q i w + R i w,?_,fun i => ?_⟩
  · simpa only [linear,Pi.add_apply,add_mul,Finset.sum_add_distrib] using h.add g
  · filter_upwards [(h.2.2.1.integrable i).prod_right_ae,(g.2.2.1.integrable i).prod_right_ae,
      hQ i,hR i] with w hq hr he he'
    rw [integral_add hq hr,he,he']

theorem scale (h : Increment a F x u b) (c : ℝ) :
    Increment a (fun i w => c * F i w) (fun i w => c * x i w)
      (fun i w => c • u i w) (fun i w => c * b i w) := by
  obtain ⟨Q,h,hQ⟩ := h
  refine ⟨fun i w => c * Q i w,?_,fun i => ?_⟩
  · simpa only [linear,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using h.const_mul c
  · filter_upwards [hQ i] with w he
    rw [integral_const_mul,he]

theorem sub (h : Increment a F x u b) (g : Increment a G y v d) :
    Increment a (fun i w => F i w - G i w) (fun i w => x i w - y i w)
      (fun i w => u i w - v i w) (fun i w => b i w - d i w) := by
  simpa only [neg_one_mul,neg_one_smul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem mul (h : Increment a F x u b) (g : Increment a G y v d) :
    Increment a (fun i w => F i w * G i w) (fun i w => x i w * y i w)
      (fun i w => y i w • u i w + x i w • v i w)
      (fun i w => b i w*y i w + x i w*d i w + inner3 (u i w) (v i w)) := by
  obtain ⟨Q,h,hQ⟩ := h
  obtain ⟨R,g,hR⟩ := g
  have ht := h.mul g (size a)
  refine ⟨_,ht.congr (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    (fun i => ae_of_all _ fun w => ?_) (fun _ => EventuallyEq.rfl),fun i => ?_⟩
  · simp only [linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
      add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  · filter_upwards [(h.2.2.1.integrable i).prod_right_ae,(g.2.2.1.integrable i).prod_right_ae,
      hQ i,hR i] with w hq hr he he'
    have hp : Integrable (fun η => linear (u i w) η * linear (v i w) η) prob :=
      (linear_mem _).integrable_mul (linear_mem _)
    rw [integral_add ((hq.mul_const _).fun_add (hr.const_mul _)) hp,
      integral_add (hq.mul_const _) (hr.const_mul _),integral_const_mul,integral_mul_const,
      he,he',linear_pair]

theorem estimate (h : Increment a F x u b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(∫ w, F i w ∂joint) -
      ((∫ w, x i w ∂prob) + (a i).val^2 * (∫ w, b i w ∂prob))| ≤ (a i).val^3 * C := by
  obtain ⟨Q,h,hQ⟩ := h
  obtain ⟨C,hc,he⟩ := h.estimate
  refine ⟨C,hc,fun i => ?_⟩
  have hh := he i
  rw [integral_prod _ (h.2.1.integrable i),integral_prod _ (h.2.2.1.integrable i),
    integral_congr_ae (hQ i),abs_of_pos (a i).2.1] at hh
  simpa only [joint,integral_fun_fst,measureReal_def,measure_univ,ENNReal.toReal_one,
    one_smul,linear_mean,integral_zero,mul_zero,add_zero] using hh

end Increment
end Hubbard.Sphere

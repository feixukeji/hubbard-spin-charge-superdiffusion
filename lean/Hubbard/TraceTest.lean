module

public import Hubbard.TraceMoment
public import Hubbard.TraceReality
public import Hubbard.TracePolynomialIntegral
public import Hubbard.TraceDriftPoly

/-! # The classical polynomial in the Taylor coefficients -/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open MeasureTheory TraceBrownian Finset
open RingSeries (orient admissible)

def mon (w : List ℕ) (ξ : ℝ) (ω : Ω) := (w.map fun q => X q ξ ω).prod

theorem mon_poly (w : List ℕ) : RandomPoly prob w.sum (mon w) := by
  induction w with
  | nil => exact RandomPoly.const _ (fun _ => 1)
  | cons q w ih =>
    have hx : RandomPoly prob q (X q) := ae_X_polynomial q
    exact hx.mul ih

theorem mon_real (w : List ℕ) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, star (mon w ξ ω) = mon w ξ ω := by
  induction w with
  | nil => simp [mon]
  | cons q w ih =>
    filter_upwards [X_real q ξ,ih] with ω hq hw
    change star (X q ξ ω * mon w ξ ω) = X q ξ ω * mon w ξ ω
    rw [star_mul,hq,hw,mul_comm]

theorem mon_orient (b : Bool) (w : List ℕ) (ξ : ℝ) (ω : Ω) :
    mon (orient b w) ξ ω = mon w ξ ω := by cases b <;> simp [mon,orient,List.prod_reverse]

variable {ι : Type*} (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ)

def polyC (ξ : ℝ) (ω : Ω) := ∑ i ∈ s, (z i:ℂ) * mon (q i) ξ ω

def poly (ξ : ℝ) (ω : Ω) := (polyC s z q ξ ω).re

def mixed (ξ : ℝ) (ω : Ω) := (m ω:ℂ) * polyC s z q ξ ω

theorem poly_real (ξ : ℝ) : ∀ᵐ ω ∂prob, (poly s z q ξ ω : ℂ) = polyC s z q ξ ω := by
  filter_upwards [ae_all_iff.mpr fun w : List ℕ => mon_real w ξ] with ω hω
  have he : star (polyC s z q ξ ω) = polyC s z q ξ ω := by
    simp only [polyC,star_sum,star_mul,hω,Complex.star_def,Complex.conj_ofReal]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem mixed_sum (b : Bool) (ξ : ℝ) (ω : Ω) :
    mixed s z q ξ ω = ∑ i ∈ s, (z i:ℂ) * moment (orient b (q i)) 1 ξ ω := by
  rw [mixed,polyC,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ * ((m ω:ℂ)^1 * mon (orient b (q i)) ξ ω)
  rw [mon_orient,pow_one,mul_left_comm]

theorem mixed_sq (b b' : Bool) (ξ : ℝ) (ω : Ω) :
    mixed s z q ξ ω ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (z i:ℂ)*(z j:ℂ) *
        moment (orient b (q i) ++ orient b' (q j)) 2 ξ ω := by
  rw [sq]
  conv_lhs => lhs; rw [mixed_sum s z q b]
  conv_lhs => rhs; rw [mixed_sum s z q b']
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [moment,moment,moment,List.map_append,List.prod_append]
  ring

theorem integrable_mixed (ξ : ℝ) : Integrable (mixed s z q ξ) prob := by
  rw [funext (mixed_sum s z q false ξ)]
  exact integrable_finsetSum s fun i _ => (integrable_moment _ _ _).const_mul _

theorem integral_mixed (b : Bool) (ξ : ℝ) :
    (∫ ω, mixed s z q ξ ω ∂prob) =
      ∑ i ∈ s, (z i:ℂ) * ∫ ω, moment (orient b (q i)) 1 ξ ω ∂prob := by
  simp_rw [mixed_sum s z q b]
  rw [integral_finsetSum _ (fun i _ => (integrable_moment _ _ _).const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul ..

theorem integrable_square (ξ : ℝ) :
    Integrable (fun ω => mixed s z q ξ ω ^ 2) prob := by
  simp_rw [mixed_sq s z q false false]
  exact integrable_finsetSum s fun _ _ => integrable_finsetSum s fun _ _ =>
    (integrable_moment _ _ _).const_mul _

theorem mixed_square_integral (p : Line.Model) (b b' : Bool) :
    (∫ ω, mixed s z q 0 ω ^ 2 ∂prob) =
      ∑ i ∈ s, ∑ j ∈ s, (z i:ℂ)*(z j:ℂ) *
        RingSeries.limitWord p false (orient b (q i) ++ orient b' (q j)) 2 := by
  simp_rw [mixed_sq s z q b b']
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum s fun _ _ =>
    (integrable_moment _ _ _).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => (integrable_moment _ _ _).const_mul _)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,moment_unmarked p _ 2 (by omega)]

theorem squareValue (p : Line.Model) :
    RingSeries.squareValue (RingSeries.limitWord p) s z q =
      ((∫ ω, (m ω)^2 * poly s z q 0 ω ^ 2 ∂prob : ℝ) : ℂ) := by
  have he : (∫ ω, mixed s z q 0 ω ^ 2 ∂prob) =
      ((∫ ω, (m ω)^2 * poly s z q 0 ω ^ 2 ∂prob : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [poly_real s z q 0] with ω hω
    simp only [mixed,Complex.ofReal_mul,Complex.ofReal_pow,hω,mul_pow]
  rw [RingSeries.squareValue]
  simp_rw [← mixed_square_integral s z q p,he]
  simp only [Fintype.sum_bool]
  ring

variable {s z q}

theorem polyC_poly {N : ℕ} (ha : admissible N s z q) :
    RandomPoly prob N (polyC s z q) := by
  refine RandomPoly.sum s (fun i t ω => (z i:ℂ) * mon (q i) t ω) ?_
  intro i hi
  refine RandomPoly.const_mul ?_ (fun _ => (z i:ℂ))
  filter_upwards [mon_poly (q i)] with ω hω
  obtain ⟨P,hP,he⟩ := hω
  exact ⟨P,hP.trans (ha.1 i hi).2.2,he⟩

theorem mixed_poly {N : ℕ} (ha : admissible N s z q) :
    RandomPoly prob N (mixed s z q) :=
  (polyC_poly ha).const_mul (fun ω => (m ω:ℂ))

end Hubbard.TraceSystem

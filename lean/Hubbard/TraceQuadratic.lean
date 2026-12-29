module

public import Hubbard.TraceAllMoments

/-! # Second-order expansions with a cubic integrable remainder

The index set can carry the initial time as well as the noise scale.
The coefficients may themselves be random and dependent.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Hubbard

variable {α J : Type*} [MeasurableSpace α]

def Quadratic (μ : Measure α) (a : J → ℝ) (F x l q : J → α → ℝ) : Prop :=
  AllMoments μ x ∧ AllMoments μ l ∧ AllMoments μ q ∧
  ∃ R : J → α → ℝ, AllMoments μ R ∧ ∀ i, ∀ᵐ w ∂μ,
    F i w = x i w + a i * l i w + a i ^ 2 * q i w + a i ^ 3 * R i w

namespace Quadratic
variable {μ : Measure α} [IsProbabilityMeasure μ] {a : J → ℝ}
  {F G x y l m q p : J → α → ℝ}

theorem zero : AllMoments μ (fun _ : J => fun _ => (0:ℝ)) := .const _

theorem fixed (h : AllMoments μ x) :
    Quadratic μ a x x (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨h,zero,zero,_,zero,fun _ => ae_of_all _ fun _ => by simp⟩

theorem const (c : ℝ) :
    Quadratic μ a (fun _ _ => c) (fun _ _ => c) (fun _ _ => 0) (fun _ _ => 0) :=
  fixed (.const _)

theorem step (ha : ∀ i, |a i| ≤ 1) : AllMoments μ (fun i _ => a i) :=
  AllMoments.bounded ha

theorem moments (h : Quadratic μ a F x l q) (ha : ∀ i, |a i| ≤ 1) : AllMoments μ F := by
  obtain ⟨hx,hl,hq,R,hR,he⟩ := h
  have A := step (μ := μ) ha
  exact (((hx.add (A.mul hl)).add ((A.pow 2).mul hq)).add ((A.pow 3).mul hR)).congr
    (fun i => (he i).mono fun _ hw => hw.symm)

omit [IsProbabilityMeasure μ] in
theorem congr (h : Quadratic μ a F x l q)
    (hF : ∀ i, F i =ᵐ[μ] G i) (hx : ∀ i, x i =ᵐ[μ] y i)
    (hl : ∀ i, l i =ᵐ[μ] m i) (hq : ∀ i, q i =ᵐ[μ] p i) :
    Quadratic μ a G y m p := by
  obtain ⟨h₀,h₁,h₂,R,hR,he⟩ := h
  refine ⟨h₀.congr hx,h₁.congr hl,h₂.congr hq,R,hR,fun i => ?_⟩
  filter_upwards [he i,hF i,hx i,hl i,hq i] with ω e e₀ e₁ e₂ e₃
  rw [← e₀,← e₁,← e₂,← e₃,e]

omit [IsProbabilityMeasure μ] in
theorem add (h : Quadratic μ a F x l q) (g : Quadratic μ a G y m p) :
    Quadratic μ a (fun i w => F i w + G i w) (fun i w => x i w + y i w)
      (fun i w => l i w + m i w) (fun i w => q i w + p i w) := by
  obtain ⟨hx,hl,hq,R,hR,he⟩ := h
  obtain ⟨hy,hm,hp,S,hS,hf⟩ := g
  refine ⟨hx.add hy,hl.add hm,hq.add hp,_,hR.add hS,fun i => ?_⟩
  filter_upwards [he i,hf i] with w he hf
  rw [he,hf]
  ring

theorem const_mul (h : Quadratic μ a F x l q) (c : ℝ) :
    Quadratic μ a (fun i w => c * F i w) (fun i w => c * x i w)
      (fun i w => c * l i w) (fun i w => c * q i w) := by
  obtain ⟨hx,hl,hq,R,hR,he⟩ := h
  have hc := AllMoments.const (J := J) (μ := μ) c
  refine ⟨hc.mul hx,hc.mul hl,hc.mul hq,_,hc.mul hR,fun i => ?_⟩
  filter_upwards [he i] with w he
  rw [he]
  ring

theorem sub (h : Quadratic μ a F x l q) (g : Quadratic μ a G y m p) :
    Quadratic μ a (fun i w => F i w - G i w) (fun i w => x i w - y i w)
      (fun i w => l i w - m i w) (fun i w => q i w - p i w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (g.const_mul (-1))

theorem mul (h : Quadratic μ a F x l q) (g : Quadratic μ a G y m p)
    (ha : ∀ i, |a i| ≤ 1) :
    Quadratic μ a (fun i w => F i w * G i w) (fun i w => x i w * y i w)
      (fun i w => l i w*y i w+x i w*m i w)
      (fun i w => q i w*y i w+x i w*p i w+l i w*m i w) := by
  have hG := g.moments ha
  obtain ⟨hx,hl,hq,R,hR,he⟩ := h
  obtain ⟨hy,hm,hp,S,hS,hf⟩ := g
  have A := step (μ := μ) ha
  have hp' := hp.add (A.mul hS)
  have hrem := (((hR.mul hG).add (hq.mul (hm.add (A.mul hp')))).add (hl.mul hp')).add (hx.mul hS)
  refine ⟨hx.mul hy,(hl.mul hy).add (hx.mul hm),((hq.mul hy).add (hx.mul hp)).add (hl.mul hm),
    _,hrem,fun i => ?_⟩
  filter_upwards [he i,hf i] with w he hf
  rw [he,hf]
  ring

theorem inverse (h : Quadratic μ a F x l q) (ha : ∀ i, |a i| ≤ 1)
    (hx : ∀ i, ∀ᵐ w ∂μ, x i w ≠ 0) (hF : ∀ i, ∀ᵐ w ∂μ, F i w ≠ 0)
    (hi : AllMoments μ (fun i w => (x i w)⁻¹))
    (hj : AllMoments μ (fun i w => (F i w)⁻¹)) :
    Quadratic μ a (fun i w => (F i w)⁻¹) (fun i w => (x i w)⁻¹)
      (fun i w => -l i w * (x i w)⁻¹^2)
      (fun i w => l i w^2 * (x i w)⁻¹^3 - q i w * (x i w)⁻¹^2) := by
  have h₁ := h.2.1.neg.mul (hi.pow 2)
  have h₂ := ((h.2.1.pow 2).mul (hi.pow 3)).sub (h.2.2.1.mul (hi.pow 2))
  let P := fun i w => (x i w)⁻¹ + a i * (-l i w * (x i w)⁻¹^2) +
    a i^2 * (l i w^2 * (x i w)⁻¹^3 - q i w * (x i w)⁻¹^2)
  have hP : Quadratic μ a P _ _ _ := ⟨hi,h₁,h₂,_,zero,fun _ => ae_of_all _ fun _ => by simp [P]⟩
  obtain ⟨_,_,_,S,hS,hprod⟩ := hP.mul h ha
  refine ⟨hi,h₁,h₂,_,hS.neg.mul hj,fun i => ?_⟩
  filter_upwards [hx i,hF i,hprod i] with w hw hw' he
  have e : P i w * F i w = 1 + a i ^ 3 * S i w := by
    rw [he]
    field_simp
    ring
  change (F i w)⁻¹ = P i w + _
  apply mul_right_cancel₀ hw'
  rw [add_mul,e,inv_mul_cancel₀ hw',mul_assoc,mul_assoc,inv_mul_cancel₀ hw']
  ring

theorem estimate (h : Quadratic μ a F x l q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      |(∫ w, F i w ∂μ) - ((∫ w, x i w ∂μ) + a i * (∫ w, l i w ∂μ) +
        a i ^ 2 * (∫ w, q i w ∂μ))| ≤ |a i|^3 * C := by
  obtain ⟨hx,hl,hq,R,hR,he⟩ := h
  obtain ⟨C,hC,h⟩ := hR.integral_le
  refine ⟨C,hC,fun i => ?_⟩
  have hl' := (hl.integrable i).const_mul (a i)
  have hq' := (hq.integrable i).const_mul (a i ^ 2)
  have hR' := (hR.integrable i).const_mul (a i ^ 3)
  rw [integral_congr_ae (he i),integral_add (((hx.integrable i).fun_add hl').fun_add hq') hR',
    integral_add ((hx.integrable i).fun_add hl') hq',integral_add (hx.integrable i) hl',
    integral_const_mul,integral_const_mul,integral_const_mul,add_sub_cancel_left,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

end Quadratic
end Hubbard

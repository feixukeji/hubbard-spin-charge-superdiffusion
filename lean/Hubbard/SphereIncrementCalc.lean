module

public import Hubbard.SphereIncrement

/-! # Calculus for the conditional drift -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Hubbard.Sphere
open TraceBrownian

theorem inner3_smul_left (c : ℝ) (u v : Direction) :
    inner3 (c • u) v = c * inner3 u v := by
  simp [inner3,Finset.mul_sum,mul_assoc]

theorem inner3_smul_right (c : ℝ) (u v : Direction) :
    inner3 u (c • v) = c * inner3 u v := by
  simp only [inner3,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem inner3_self {u : Direction} (hu : unit u) : inner3 u u = 1 := by
  simpa only [inner3,Fin.sum_univ_three,← sq] using! hu

theorem linear_smul (c : ℝ) (u : Direction) (ω : Ω) : linear (c • u) ω = c * linear u ω := by
  simp only [linear,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem linear_sq (v : Direction) : Integrable (fun η => linear v η ^ 2) prob := by
  simp only [sq]
  exact (linear_mem v).integrable_mul (linear_mem v)

theorem linear_second (v : Direction) : (∫ η, linear v η ^ 2 ∂prob) = inner3 v v := by
  simp only [sq]
  exact linear_pair v v

namespace Increment
variable {J : Type*} {a : J → Size} {F G : J → Ω × Ω → ℝ}
  {x y b d : J → Ω → ℝ} {u v : J → Ω → Direction}

theorem replace (h : Increment a F x u b)
    (hu : ∀ i, ∀ᵐ ω ∂prob, u i ω = v i ω) (hb : ∀ i, ∀ᵐ ω ∂prob, b i ω = d i ω) :
    Increment a F x v d :=
  h.congr (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl) hu hb

theorem inv (h : Increment a F x u b)
    (hx : ∀ i, ∀ᵐ w ∂prob, 0 < x i w) (hF : ∀ i, ∀ᵐ w ∂joint, 0 < F i w)
    (hi : AllMoments prob (fun i w => (x i w)⁻¹))
    (hj : AllMoments joint (fun i w => (F i w)⁻¹)) :
    Increment a (fun i w => (F i w)⁻¹) (fun i w => (x i w)⁻¹)
      (fun i w => (-(x i w)⁻¹^2) • u i w)
      (fun i w => inner3 (u i w) (u i w) * (x i w)⁻¹^3 - b i w * (x i w)⁻¹^2) := by
  obtain ⟨Q,h,hQ⟩ := h
  have hp i := (Measure.quasiMeasurePreserving_fst (ν := prob)).ae (hx i)
  have ht := h.inverse (size a) (fun i => (hp i).mono fun _ he => he.ne')
    (fun i => (hF i).mono fun _ he => he.ne') hi.fst hj
  refine ⟨_,ht.congr (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    (fun i => ae_of_all _ fun w => ?_) (fun _ => EventuallyEq.rfl),fun i => ?_⟩
  · dsimp only
    rw [linear_smul]; ring
  filter_upwards [(h.2.2.1.integrable i).prod_right_ae,hQ i] with w hq he
  rw [integral_sub ((linear_sq _).mul_const _) (hq.mul_const _),integral_mul_const,
    integral_mul_const,linear_second,he]

theorem log (h : Increment a F x u b)
    (hx : ∀ i, ∀ᵐ w ∂prob, 0 < x i w) (hF : ∀ i, ∀ᵐ w ∂joint, 0 < F i w)
    (hi : AllMoments prob (fun i w => (x i w)⁻¹))
    (hj : AllMoments joint (fun i w => (F i w)⁻¹)) :
    Increment a (fun i w => Real.log (F i w)) (fun i w => Real.log (x i w))
      (fun i w => (x i w)⁻¹ • u i w)
      (fun i w => b i w * (x i w)⁻¹ - (1/2)*(inner3 (u i w) (u i w) * (x i w)⁻¹^2)) := by
  obtain ⟨Q,h,hQ⟩ := h
  have hp i := (Measure.quasiMeasurePreserving_fst (ν := prob)).ae (hx i)
  have ht := h.log (size a) (fun i => (a i).2.1.ne') hp hF hi.fst hj
  refine ⟨_,ht.congr (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    (fun i => ae_of_all _ fun w => ?_) (fun _ => EventuallyEq.rfl),fun i => ?_⟩
  · dsimp only
    rw [linear_smul,mul_comm]
  filter_upwards [(h.2.2.1.integrable i).prod_right_ae,hQ i] with w hq he
  simp only [mul_pow]
  rw [integral_sub (hq.mul_const _) (((linear_sq _).mul_const _).const_mul _),
    integral_const_mul,integral_mul_const,integral_mul_const,linear_second,he]

theorem sq (h : Increment a F x u b) :
    Increment a (fun i w => F i w ^ 2) (fun i w => x i w ^ 2)
      (fun i w => (2*x i w) • u i w)
      (fun i w => 2*x i w*b i w + inner3 (u i w) (u i w)) := by
  simp only [_root_.sq]
  refine (h.mul h).replace (fun i => ae_of_all _ fun w => ?_) (fun i => ae_of_all _ fun w => ?_)
  · rw [← add_smul,two_mul]
  · ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → J → Ω × Ω → ℝ}
    {x b : ι → J → Ω → ℝ} {v : ι → J → Ω → Direction}
    (h : ∀ i ∈ s, Increment a (F i) (x i) (v i) (b i)) :
    Increment a (fun j w => ∑ i ∈ s, F i j w) (fun j w => ∑ i ∈ s, x i j w)
      (fun j w => ∑ i ∈ s, v i j w) (fun j w => ∑ i ∈ s, b i j w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow (h : Increment a F x u b) (n : ℕ) :
    Increment a (fun i w => F i w ^ n) (fun i w => x i w ^ n)
      (fun i w => ((n:ℝ)*x i w^(n-1)) • u i w)
      (fun i w => (n:ℝ)*x i w^(n-1)*b i w +
        (n:ℝ)*((n:ℝ)-1)/2*x i w^(n-2)*inner3 (u i w) (u i w)) := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,zero_smul,zero_div,add_zero,pow_zero]; exact const 1
  | succ n ih =>
    refine (ih.mul h).congr (fun i => ae_of_all _ fun w => (pow_succ _ _).symm)
      (fun i => ae_of_all _ fun w => (pow_succ _ _).symm)
      (fun i => ae_of_all _ fun w => ?_) (fun i => ae_of_all _ fun w => ?_)
    · dsimp only
      rw [smul_smul,← add_smul]
      congr 1
      cases n <;> simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_zero,pow_succ] <;> ring
    · dsimp only
      rw [inner3_smul_left]
      rcases n with _|(_|n) <;>
        simp only [Nat.cast_succ,Nat.cast_zero,pow_succ,
          Nat.succ_sub_succ_eq_sub,Nat.sub_zero] <;> ring

end Increment
end Hubbard.Sphere

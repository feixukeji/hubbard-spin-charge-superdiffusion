module

public import Hubbard.SphereFourthDrift

/-!
# Fourth moment of a sum with a bounded drift correction

The drift of `S² + H` controls the second moment at every intermediate
time. In `S⁴ + 6 S² H` the terms containing `S²` times the quadratic
variation cancel. The remaining drift can be integrated using just the
second moment and the pointwise bounds on the correction and noises.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Hubbard.Sphere
open TraceBrownian

namespace Fourth

variable {ι : Type*} {r : ι → ℝ} {S H B : Field ι} {G V : State ι → Direction}
  {C k : ℝ}

def Bounds (r : ι → ℝ) (H B : Field ι) (G V : State ι → Direction) (C k : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ᵐ ω ∂prob, let x := state r t ω
    |H x| ≤ C ∧ B x ≤ C*k ∧ inner3 (G x) (G x) ≤ C*k^2 ∧ |inner3 (G x) (V x)| ≤ C*k

private theorem change_drift {F b d : Field ι} {v : State ι → Direction}
    (h : Evolves r F v b) (he : ∀ x, b x = d x) : Evolves r F v d := by
  rw [← funext he]
  exact h

theorem corrected_square (hS : Evolves r S G (fun _ => 0))
    (hH : Evolves r H V (fun x => B x - inner3 (G x) (G x))) :
    Evolves r (fun x => S x ^ 2 + H x) (fun x => (2*S x) • G x + V x) B := by
  refine change_drift (hS.sq.add hH) fun x => ?_
  ring

def correction (S H : Field ι) : Field ι := fun x => S x ^ 4 + 6 * (S x ^ 2 * H x)

def rate (S H B : Field ι) (G V : State ι → Direction) : Field ι := fun x =>
  6*S x^2*B x + 6*H x*inner3 (G x) (G x) + 12*S x*inner3 (G x) (V x)

theorem corrected_fourth (hS : Evolves r S G (fun _ => 0))
    (hH : Evolves r H V (fun x => B x - inner3 (G x) (G x))) :
    ∃ v, Evolves r (correction S H) v (rate S H B G V) := by
  refine ⟨_, change_drift ((hS.pow 4).add ((hS.sq.mul hH).const_mul 6)) fun x => ?_⟩
  norm_num [rate, inner3_smul_left]
  ring

private theorem rate_le {x : State ι} (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hh : |H x| ≤ C) (hb : B x ≤ C*k) (ha : inner3 (G x) (G x) ≤ C*k^2)
    (hv : |inner3 (G x) (V x)| ≤ C*k) :
    rate S H B G V x ≤ 12*C*k*S x^2 + (6*C^2+6*C)*k^2 := by
  have ha₀ : 0 ≤ inner3 (G x) (G x) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hb (sq_nonneg (S x))
  have h₂ := mul_le_mul (le_trans (le_abs_self _) hh) ha ha₀ hC
  have h₃ : S x * inner3 (G x) (V x) ≤ |S x| * (C*k) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h₄ : 2 * |S x| ≤ S x^2 + 1 := by nlinarith [sq_nonneg (|S x| - 1), sq_abs (S x)]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (mul_nonneg hC (zero_le_one.trans hk))
  have h₆ := mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : 2 ≠ 0)) hC
  unfold rate
  linarith only [h₁, h₂, h₃, h₅, h₆]

private theorem average_le_affine {F U : Field ι} {t a b : ℝ}
    (hF : Integrable (fun ω => F (state r t ω)) prob)
    (hU : Integrable (fun ω => U (state r t ω)) prob)
    (h : ∀ᵐ ω ∂prob, F (state r t ω) ≤ a * U (state r t ω) + b) :
    average r F t ≤ a * average r U t + b := by
  unfold average
  refine (integral_mono_ae hF ((hU.const_mul a).fun_add (integrable_const b)) h).trans_eq ?_
  rw [integral_add (hU.const_mul a) (integrable_const b), integral_const_mul]
  simp [measureReal_def]

variable [Fintype ι] [Nonempty ι]

/-- The second moment bound is uniform in the observation time. -/
theorem second_le (hC : 1 ≤ C) (hk : 1 ≤ k) (hS : Evolves r S G (fun _ => 0))
    (hH : Evolves r H V (fun x => B x - inner3 (G x) (G x)))
    (h₀ : S (fun _ => 1, 0, 0) = 0) (hb : Bounds r H B G V C k)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    average r (fun x => S x ^ 2) t ≤ 3*C*k := by
  have h := corrected_square hS hH
  have hd : ∀ s ∈ Set.Icc 0 t, average r B s ≤ C*k := by
    intro s hs
    refine (integral_mono_ae (h.drift_integrable hs.1) (integrable_const (C*k))
      ((hb s hs.1 (hs.2.trans ht')).mono fun _ hw => hw.2.1)).trans_eq ?_
    simp [measureReal_def]
  have hu := h.drift.le_of_bound ht hd
  rw [average_zero, h₀] at hu
  obtain ⟨ω, hω⟩ := (hb 0 le_rfl zero_le_one).exists
  have hinit := (abs_le.mp hω.1).2
  rw [state_zero] at hinit
  have he : average r (fun x => S x ^ 2) t ≤ 1 * average r (fun x => S x ^ 2 + H x) t + C := by
    refine average_le_affine (hS.sq.integrable ht) (h.integrable ht) ?_
    filter_upwards [hb t ht ht'] with w hw
    linarith only [(abs_le.mp hw.1).1]
  have hc := zero_le_one.trans hC
  linarith only [hu, hinit, he, le_mul_of_one_le_right hc hk,
    mul_le_of_le_one_left (mul_nonneg hc (zero_le_one.trans hk)) ht']

/-- The integral of the actual fourth power, after removing the terminal
correction. Its constant depends only on the common bound `C`. -/
theorem fourth_le (hC : 1 ≤ C) (hk : 1 ≤ k) (hS : Evolves r S G (fun _ => 0))
    (hH : Evolves r H V (fun x => B x - inner3 (G x) (G x)))
    (h₀ : S (fun _ => 1, 0, 0) = 0) (hb : Bounds r H B G V C k) :
    average r (fun x => S x ^ 4) 1 ≤ (60*C^2+6*C)*k^2 := by
  have hc := zero_le_one.trans hC
  have hk₀ := zero_le_one.trans hk
  have hs {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) := second_le hC hk hS hH h₀ hb ht ht'
  obtain ⟨v, h⟩ := corrected_fourth hS hH
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, average r (rate S H B G V) t ≤ (42*C^2+6*C)*k^2 := by
    intro t ht
    calc
      _ ≤ 12*C*k * average r (fun x => S x ^ 2) t + (6*C^2+6*C)*k^2 := by
        refine average_le_affine (h.drift_integrable ht.1) (hS.sq.integrable ht.1) ?_
        filter_upwards [hb t ht.1 ht.2] with w hw
        exact rate_le hc hk hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (hs ht.1 ht.2) (by positivity : 0 ≤ 12*C*k)]
  have hu := h.drift.le_of_bound zero_le_one hd
  rw [average_zero, show correction S H (fun _ => 1,0,0) = 0 by simp [correction, h₀]] at hu
  have he : average r (fun x => S x ^ 4) 1 ≤ average r (correction S H) 1 +
      6*C * average r (fun x => S x ^ 2) 1 := by
    have hi := h.integrable zero_le_one
    have hj := (hS.sq.integrable zero_le_one).const_mul (6*C)
    unfold average
    refine (integral_mono_ae ((hS.pow 4).integrable zero_le_one) (hi.fun_add hj) ?_).trans_eq ?_
    · filter_upwards [hb 1 zero_le_one le_rfl] with w hw
      simp only [correction]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hw.1).1
        (sq_nonneg (S (state r 1 w)))]
    · rw [integral_add hi hj, integral_const_mul]
  have hrem := mul_le_mul_of_nonneg_left (hs zero_le_one le_rfl) (by positivity : 0 ≤ 6*C)
  linarith only [hu, he, hrem,
    mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : 2 ≠ 0)) (sq_nonneg C)]

end Fourth

/-- The constant is chosen before the index type, the scales and the
observables. The drift bound on `B` is only one-sided. -/
theorem fourth_moment (C : ℝ) (hC : 1 ≤ C) :
    ∃ K > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
        (S H B : Field ι) (G V : State ι → Direction),
      Evolves r S G (fun _ => 0) →
      Evolves r H V (fun x => B x - inner3 (G x) (G x)) →
      S (fun _ => 1, 0, 0) = 0 →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ᵐ ω ∂prob, let x := state r t ω
        |H x| ≤ C ∧ B x ≤ C*(k : ℝ) ∧ inner3 (G x) (G x) ≤ C*(k : ℝ)^2 ∧
          |inner3 (G x) (V x)| ≤ C*(k : ℝ)) →
      lpNorm (fun ω => S (state r 1 ω)) 4 prob ≤ K * Real.sqrt k := by
  have hc := zero_lt_one.trans_le hC
  refine ⟨(60*C^2+6*C)^((4 : ℝ)⁻¹), by positivity, ?_⟩
  intro k hk ι inst ne r S H B G V hS hH h₀ hb
  have h := Fourth.fourth_le hC (by exact_mod_cast hk : 1 ≤ (k : ℝ)) hS hH h₀ hb
  have he (x : ℝ) : ‖x‖ ^ (4 : ℝ) = x^4 := by
    rw [Real.rpow_ofNat, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by finiteness)
    (hS.integrable zero_le_one).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [he]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
    (by positivity : 0 ≤ (4 : ℝ)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    Real.sqrt_eq_rpow]
  norm_num

end Hubbard.Sphere

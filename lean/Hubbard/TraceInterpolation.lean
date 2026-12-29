module

public import Hubbard.TraceNodes
public import Hubbard.TraceTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform degree choices for interpolation and Taylor replacement

The same constants work for all complete complex normed spaces. The
outer circle is chosen so that the Taylor tail absorbs both the sum of
the absolute interpolation weights and the quadratic growth of the
function. For Taylor replacement the degree also dominates the requested
quadratic decay exponent in the order parameter.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceNodes

def outerFactor (c : ℝ) := 2 * Real.exp (c+3)

def degreeFactor (C c : ℝ) := max 4 (4*C + 2*C*(1 + outerFactor c ^ 2))

variable {C c r : ℝ}

theorem outerFactor_ge (hc : 0 < c) : 4 ≤ outerFactor c := by
  unfold outerFactor
  linarith [Real.add_one_le_exp (c+3)]

theorem degreeFactor_ge (C c : ℝ) : 4 ≤ degreeFactor C c := le_max_left _ _

theorem degreeFactor_one (C c : ℝ) : 1 ≤ degreeFactor C c :=
  le_trans (by norm_num) (degreeFactor_ge C c)

private theorem growth_le {u Q S : ℝ} (hC : 0 < C) (hQ : 1 ≤ Q) (hS : 1 ≤ S)
    (hr : r^2 ≤ S) (hu : u ≤ 2*Q) :
    4*C + C*u*(1 + (outerFactor c*r)^2) ≤ degreeFactor C c * Q * S := by
  have h₁ : 4*C ≤ 4*C*(Q*S) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hQ hS)
  have h₂ : 1 + (outerFactor c*r)^2 ≤ (1 + outerFactor c ^ 2) * S := by
    rw [mul_pow, add_mul, one_mul]
    exact add_le_add hS (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  calc
    _ ≤ 4*C*(Q*S) + C*(2*Q)*((1 + outerFactor c ^ 2)*S) :=
      add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hu hC.le) h₂
        (by positivity) (by positivity))
    _ = (4*C + 2*C*(1 + outerFactor c ^ 2))*Q*S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

/-- The extra three units in the exponent pay for `exp (2N)` from the
weights and `exp N` from the outer-circle bound, including its prefactor. -/
private theorem exp_error_le {N : ℕ} {T W : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hN : 4*C + T ≤ (N:ℝ)) (hW : W ≤ Real.exp (2*(N:ℝ))) :
    (1+W) * (2*(C*Real.exp T)*(2/outerFactor c)^(N+1)) ≤ Real.exp (-c*(N:ℝ)) := by
  have hw : 1+W ≤ 2*Real.exp (2*(N:ℝ)) := by
    linarith [Real.one_le_exp (show 0 ≤ 2*(N:ℝ) by positivity)]
  have hd : 2 / outerFactor c = Real.exp (-(c+3)) := by
    rw [outerFactor, Real.exp_neg]
    field_simp
  have h₄ : 4*C ≤ Real.exp (4*C) := by linarith [Real.add_one_le_exp (4*C)]
  rw [hd, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  calc
    _ = 4*C * Real.exp (2*(N:ℝ) + T + ((N:ℝ)+1)*(-(c+3))) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (4*C) * Real.exp (2*(N:ℝ) + T + ((N:ℝ)+1)*(-(c+3))) :=
      mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hN, hc]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem interpolation_of_degree (hC : 0 < C) (hc : 0 < c) (hr : 1 ≤ r) {N : ℕ}
    (hN : degreeFactor C c * r^2 ≤ (N:ℝ)) (f : ℂ → E) (hf : Differentiable ℂ f)
    (hg : ∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (C * (1 + ‖w‖^2))) :
    ‖f (target r) - ∑ i : Fin (N+1), weight r N i • f (node r N i)‖ ≤ Real.exp (-c*(N:ℝ)) := by
  have hr' := zero_lt_one.trans_le hr
  have hN' : 1 ≤ N := Nat.one_le_cast.mp
    ((one_le_mul_of_one_le_of_one_le (degreeFactor_one C c) (one_le_pow₀ hr)).trans hN)
  let T := C * (1 + (outerFactor c*r)^2)
  have hT : 4*C + T ≤ (N:ℝ) := by
    refine le_trans ?_ hN
    simpa only [T, mul_one] using growth_le (c := c) (r := r) (Q := 1) (u := 1)
      hC le_rfl (one_le_pow₀ hr) le_rfl (by norm_num)
  have hb (w : ℂ) (hw : ‖w‖ = outerFactor c*r) : ‖f w‖ ≤ C * Real.exp T := by
    simpa only [hw, T] using hg w
  have hx (i : Fin (N+1)) : ‖(node r N i : ℂ)‖ ≤ 2*r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_node_le hr' hN' i
  exact (TraceTaylor.interpolation_bound hf hr' (outerFactor_ge hc) (by positivity) hb N
    (fun i => (node r N i : ℂ)) (weight r N) (target r) hx (norm_target_le hr')
    (sum_weight_pow hr' hN')).trans (exp_error_le hC hc hT (sum_norm_weight_le hr' hN'))

theorem taylor_of_degree (hC : 0 < C) (hc : 0 < c) (hr : 1 ≤ r) {q d : ℕ} (hq : 1 ≤ q)
    (hd : degreeFactor C c * (q:ℝ)^3 * (1+r^2) ≤ (d:ℝ))
    (f : ℂ → E) (hf : Differentiable ℂ f)
    (hg : ∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (C * ((q:ℝ)+1) * (1 + ‖w‖^2)))
    (z : ℂ) (hz : ‖z‖ ≤ 2*r) :
    ‖f z - TraceTaylor.taylor f d z‖ ≤ Real.exp (-c * ((q:ℝ)+1)^2 * (1+r^2)) := by
  have hq' : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  have hq₁ : (q:ℝ)+1 ≤ 2*(q:ℝ)^3 := by
    linarith [le_self_pow₀ hq' (by decide : 3 ≠ 0)]
  have hq₂ : ((q:ℝ)+1)^2 ≤ degreeFactor C c * (q:ℝ)^3 := by
    calc
      _ ≤ (2*(q:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4*(q:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul (degreeFactor_ge C c) (pow_le_pow_right₀ hq' (by decide))
        (sq_nonneg _) (le_trans (by norm_num) (degreeFactor_ge C c))
  have htarget := (mul_le_mul_of_nonneg_right hq₂ (show 0 ≤ 1+r^2 by positivity)).trans hd
  let T := C * ((q:ℝ)+1) * (1 + (outerFactor c*r)^2)
  have hT : 4*C + T ≤ (d:ℝ) :=
    (growth_le hC (one_le_pow₀ hq') (le_add_of_nonneg_right (sq_nonneg r))
      (le_add_of_nonneg_left zero_le_one) hq₁).trans hd
  have hb (w : ℂ) (hw : ‖w‖ = outerFactor c*r) : ‖f w‖ ≤ C * Real.exp T := by
    simpa only [hw, T] using hg w
  refine (TraceTaylor.taylor_remainder hf (zero_lt_one.trans_le hr) (outerFactor_ge hc)
    (by positivity) hb d hz).trans ?_
  calc
    _ ≤ Real.exp (-c*(d:ℝ)) := by
      simpa only [add_zero, one_mul] using exp_error_le hC hc hT
        (Real.exp_pos (2*(d:ℝ))).le
    _ ≤ _ := by
      rw [Real.exp_le_exp, mul_assoc (-c)]
      exact mul_le_mul_of_nonpos_left htarget (neg_nonpos.mpr hc.le)

end

/-- One quadratic degree rule works uniformly in the radius, the function
and its Banach codomain. -/
theorem uniform_interpolation (hC : 0 < C) (hc : 0 < c) :
    ∃ A ≥ (1 : ℝ), ∀ r : ℝ, 1 ≤ r →
      let N := ⌈A*r^2⌉₊
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E),
        Differentiable ℂ f → (∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (C * (1 + ‖w‖^2))) →
        ‖f (target r) - ∑ i : Fin (N+1), weight r N i • f (node r N i)‖ ≤ Real.exp (-c*(N:ℝ)) := by
  refine ⟨degreeFactor C c, degreeFactor_one C c, ?_⟩
  intro r hr N E instE instℂ instComplete f hf hg
  exact interpolation_of_degree hC hc hr (Nat.le_ceil _) f hf hg

/-- Uniform Taylor replacement for all positive orders and all points of
the closed disk of radius `2*r`. -/
theorem uniform_taylor (hC : 0 < C) (hc : 0 < c) :
    ∃ A ≥ (1 : ℝ), ∀ r : ℝ, 1 ≤ r → ∀ q : ℕ, 1 ≤ q →
      let d := ⌈A*(q:ℝ)^3*(1+r^2)⌉₊
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : ℂ → E),
        Differentiable ℂ f → (∀ w : ℂ, ‖f w‖ ≤ C * Real.exp (C * ((q:ℝ)+1) * (1 + ‖w‖^2))) →
        ∀ z : ℂ, ‖z‖ ≤ 2*r →
          ‖f z - TraceTaylor.taylor f d z‖ ≤ Real.exp (-c * ((q:ℝ)+1)^2 * (1+r^2)) := by
  refine ⟨degreeFactor C c, degreeFactor_one C c, ?_⟩
  intro r hr q hq d E instE instℂ instComplete f hf hg z hz
  exact taylor_of_degree hC hc hr hq (Nat.le_ceil _) f hf hg z hz

end Hubbard.TraceNodes

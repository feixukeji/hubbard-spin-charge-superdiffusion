module

public import Hubbard.LineRingWindow
public import Hubbard.Subballistic

/-!
# Uniform subballistic control on the periodic matrix integral

The comparison with the line includes short times, where one only needs
the norm of the initial current. We retain the exponential error at the
last time and absorb it into the coefficient at intermediate times.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable (p : Model) (q : Channel) {C γ u T L : ℝ}

def base (C : ℝ) := max (‖lineCurrent p q 0‖ ^ 2) C

theorem base_nonneg (C : ℝ) : 0 ≤ base p q C :=
  (sq_nonneg _).trans (le_max_left ..)

def coefficient (C : ℝ) := Real.sqrt (base p q C + 2 * cost p)

theorem coefficient_nonneg (C : ℝ) : 0 ≤ coefficient p q C := Real.sqrt_nonneg _

theorem length_le (hT : 0 ≤ T) (hw : speed * (1+T) ≤ L) : 1 + T ≤ L :=
  (le_mul_of_one_le_left (by positivity) one_le_speed).trans hw

theorem line_bound (hγ : γ ≤ 1)
    (hs : ∀ t : ℝ, 1 ≤ t → tD (lineDiffusion p q) t ≤ C * t^(2-γ))
    (hL : 1 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ L) :
    ‖integrated (lineCurrent p q) u‖^2 ≤ base p q C * L^(2-γ) := by
  have he : 0 ≤ 2-γ := by linarith
  rcases le_total 1 u with hu₁|hu₁
  · rw [integrated_norm_sq]
    exact (hs u hu₁).trans (mul_le_mul (le_max_right ..)
      (Real.rpow_le_rpow hu hu' he) (Real.rpow_nonneg hu _) (base_nonneg p q C))
  · have h := (lineCurrent_orbit p q).integrated_bound u
    rw [abs_of_nonneg hu] at h
    have hb := h.trans (mul_le_of_le_one_right (norm_nonneg _) hu₁)
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right
        (base_nonneg p q C) (Real.one_le_rpow hL he)))

theorem energy_bound (n : ℕ) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (hu : 0 ≤ u) (hut : u ≤ T) :
    ringNorm p (integratedTotal p q n u)^2 ≤ ((2*n:ℕ):ℝ) *
      (‖integrated (lineCurrent p q) u‖^2 +
        2 * cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ))) := by
  have hL := length_le (hu.trans hut) hw
  have hp : 0 < ((2*n:ℕ):ℝ) := by linarith
  rw [← inv_mul_le_iff₀ hp]
  linarith [(le_abs_self _).trans (RingWindow.window p q n hw hu hut)]

/-- Intermediate times, with a coefficient uniform throughout the time window. -/
theorem integrated_bound (hγ : γ ≤ 1)
    (hs : ∀ t : ℝ, 1 ≤ t → tD (lineDiffusion p q) t ≤ C * t^(2-γ))
    (n : ℕ) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (hu : 0 ≤ u) (hut : u ≤ T) :
    ringNorm p (integratedTotal p q n u) ≤
      coefficient p q C * ((2*n:ℕ):ℝ) ^ (3/2-γ/2) := by
  have hT := hu.trans hut
  have hl := length_le hT hw
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by linarith
  have hp := zero_lt_one.trans_le hL
  have hc := cost_pos p
  have hd := decay_pos p
  have h₀ := base_nonneg p q C
  have h₁ := line_bound p q hγ hs hL hu (by linarith)
  have h₂ : Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)) ≤ ((2*n:ℕ):ℝ) ^ (2-γ) :=
    le_trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) hp.le)) (Real.one_le_rpow hL (by linarith))
  apply le_of_sq_le_sq _ (mul_nonneg (coefficient_nonneg p q C) (Real.rpow_nonneg hp.le _))
  rw [mul_pow,coefficient,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hp.le,
    show (3/2-γ/2)*↑(2:ℕ) = 1+(2-γ) by push_cast; ring,
    Real.rpow_add hp,Real.rpow_one]
  calc
    _ ≤ _ := energy_bound p q n hw hu hut
    _ ≤ ((2*n:ℕ):ℝ) * (base p q C * ((2*n:ℕ):ℝ)^(2-γ) +
          2 * cost p * ((2*n:ℕ):ℝ)^(2-γ)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) hp.le
    _ = _ := by ring

/-- Any positive saving may be decreased to at most one, so that the
polynomial moment error is absorbed by the same power of L. -/
theorem relax_power (hs : ∀ t : ℝ, 1 ≤ t → tD (lineDiffusion p q) t ≤ C * t^(2-γ))
    (t : ℝ) (ht : 1 ≤ t) :
    tD (lineDiffusion p q) t ≤ C * t^(2-min γ 1) := by
  have h := hs 1 le_rfl
  rw [← integrated_norm_sq, Real.one_rpow, mul_one] at h
  exact (hs t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub_left (min_le_left _ _) _))
    ((sq_nonneg _).trans h))

theorem section5_bound (h : Section5Input (lineCurrent p q))
    (t : ℝ) (ht : 1 ≤ t) :
    tD (lineDiffusion p q) t ≤ 16 * h.expansion.C ^ 2 *
      t ^ (2 - min (Section5Input.gamma h.expansion.κ) 1) := by
  apply relax_power p q _ t ht
  intro s hst
  rw [← lineCurrent_diffusion]
  exact h.power_upper_at hst

end Hubbard.Line.RingTest

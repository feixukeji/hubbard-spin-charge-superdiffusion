module

public import Hubbard.LineRingWindowGreen
public import Hubbard.LineRingWindowSpatial
public import Hubbard.LineCurrentOrbit

/-!
# The ring comparison in Section 7

For every even length above a fixed multiple of 1+T, the Gibbs norm
squared of the integrated periodic current per site differs from the
infinite-chain energy by an exponentially small amount. The estimate
is simultaneous for all integration times from zero through T.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) (q : Channel) {u T t : ℝ}

theorem perSiteCorr_bound (n : ℕ) (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ)) :
    ((2*n:ℕ):ℝ)^2 * ‖perSiteCorr p q n t - totalCorr p q t‖ ≤
      cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)) := by
  have hn := (speed_bounds hw).1
  let _ : NeZero n := ⟨by omega⟩
  rw [perSiteCorr_eq,totalCorr,← Complex.re_tsum (summable_currentCorr p q t),
    ← Complex.sub_re,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
    (spatial_weighted p q hw)

theorem dbl_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {L E : ℝ} (hL : 0 < L) (he : 0 ≤ E) (hu : 0 ≤ u) (hu' : u ≤ L)
    (h : ∀ s ∈ Set.Icc 0 u, L^2 * ‖f s - g s‖ ≤ E) :
    |dbl f u - dbl g u| ≤ E := by
  have hc : Continuous (fun s => u - s) := continuous_const.sub continuous_id
  have hb (s : ℝ) (hs : s ∈ Set.uIoc 0 u) :
      ‖(u-s)*f s - (u-s)*g s‖ ≤ E/L := by
    rw [Set.uIoc_of_le hu] at hs
    have h₀ := hs.1.le
    have h₁ := hs.2
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),
      le_div_iff₀ hL]
    calc
      _ ≤ L * ‖f s - g s‖ * L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hL.le
      _ = L^2 * ‖f s - g s‖ := by ring
      _ ≤ E := h s ⟨h₀,h₁⟩
  rw [dbl_kernel hf,dbl_kernel hg,← intervalIntegral.integral_sub
    (f := fun s => (u-s)*f s) (g := fun s => (u-s)*g s)
    ((hc.mul hf).intervalIntegrable _ _) ((hc.mul hg).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [sub_zero,abs_of_nonneg hu]
  exact (mul_le_mul_of_nonneg_left hu' (div_nonneg he hL.le)).trans_eq
    (div_mul_cancel₀ _ hL.ne')

/-- The energy estimate (ring), with a constant independent of the channel. -/
theorem window (n : ℕ) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (hu : 0 ≤ u) (hut : u ≤ T) :
    |((2*n:ℕ):ℝ)⁻¹ * ringNorm p (integratedTotal p q n u)^2 -
      ‖integrated (lineCurrent p q) u‖^2| ≤
      2 * cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)) := by
  have hs : 0 < speed := zero_lt_one.trans_le one_le_speed
  have hT := hu.trans hut
  have hL := lt_of_lt_of_le (mul_pos hs (by positivity : 0 < 1+T)) hw
  have h₁ : u ≤ ((2*n:ℕ):ℝ) := le_trans (by linarith : u ≤ 1+T)
    ((le_mul_of_one_le_left (by positivity) one_le_speed).trans hw)
  have hb := dbl_bound (continuous_perSiteCorr p q n) (continuous_totalCorr p q)
    hL (mul_nonneg (cost_pos p).le
      (Real.exp_pos (-(decay p/2) * ((2*n:ℕ):ℝ))).le) hu h₁
  rw [green_kubo_per_site,(lineCurrent_orbit p q).green_kubo,lineCurrent_correlation,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb ?_) (by norm_num)
  intro s hst
  exact perSiteCorr_bound p q n ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by rw [abs_of_nonneg hst.1]; exact hst.2.trans hut)) hs.le).trans hw)

end Hubbard.Line.RingWindow

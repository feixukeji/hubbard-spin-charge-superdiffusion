module

public import Hubbard.LineMomentum
public import Hubbard.Current
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Entire vectors and the microscopic generator at arbitrary momentum

First compute the scalar derivative of the Fourier sum. The resulting
kernel gives norm continuity of analytic vectors. Testing the Taylor
remainder against itself upgrades the scalar derivative to a Hilbert
space derivative, with no assumption about a domain of an unbounded
operator. Strong continuity then extends to the separated completion.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace

namespace Hubbard.Line

variable (p : Model) (k : ℝ) {X Y : Family}

def modeSum (hx : Local X) (hy : Local Y) (z : ℂ) : ℂ :=
  ∑' x : ℤ, phase k x * chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))

theorem Local.hasDerivAt_modeSum (hx : Local X) (hy : Local Y) (z : ℂ) :
    HasDerivAt (modeSum p k hx hy) (Complex.I * modeSum p k hx (hy.delta_local p) z) z := by
  let F (x : ℤ) (w : ℂ) :=
    phase k x * chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy w))
  have hd (x : ℤ) (w : ℂ) : HasDerivAt (F x)
      (Complex.I * (phase k x * chainCov p (ofQuasi hx.quasi)
        (translate x (localOrbit p (hy.delta_local p) w)))) w :=
    ((hx.hasDerivAt_chainCov_orbit p hy x w).const_mul (phase k x)).congr_deriv
      (mul_left_comm _ _ _)
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy (‖z‖+1)
  have hu : IsOpen {w : ℂ | ‖w‖ < ‖z‖+1} := isOpen_lt continuous_norm continuous_const
  have hz : z ∈ {w : ℂ | ‖w‖ < ‖z‖+1} := by simp
  have hb : ∀ x : ℤ, ∀ w ∈ {w : ℂ | ‖w‖ < ‖z‖+1}, ‖F x w‖ ≤ g x := by
    intro x w hw
    simpa only [F, norm_mul, norm_phase, one_mul] using h x w (le_of_lt hw)
  have hd' (x : ℤ) : DifferentiableOn ℂ (F x) {w : ℂ | ‖w‖ < ‖z‖+1} :=
    fun w _ => (hd x w).differentiableAt.differentiableWithinAt
  have hD := (Complex.differentiableOn_tsum_of_summable_norm hg hd' hu hb).differentiableAt
    (hu.mem_nhds hz)
  have hs := Complex.hasSum_deriv_of_summable_norm hg hd' hu hb hz
  have he : HasSum (fun x => deriv (F x) z) (Complex.I * modeSum p k hx (hy.delta_local p) z) :=
    ((summable_phase_mul k (hx.summable_chainCov_orbit p (hy.delta_local p) z)).hasSum.mul_left
      Complex.I).congr_fun fun x => (hd x z).deriv
  exact hD.hasDerivAt.congr_deriv (hs.unique he)

theorem Local.continuous_modeSum (hx : Local X) (hy : Local Y) :
    Continuous (modeSum p k hx hy) :=
  continuous_iff_continuousAt.mpr fun z => (hx.hasDerivAt_modeSum p k hy z).continuousAt

theorem Local.continuous_modeOrbit (hx : Local X) : Continuous (modeOrbit p k hx) := by
  have hp := hx.adjoint.continuous_modeSum p k hx
  have hc : Continuous (fun u : ℂ × ℂ =>
      (inner ℂ (modeOrbit p k hx u.1) (modeOrbit p k hx u.2)).re) := by
    simp only [inner_modeOrbit]
    exact Complex.continuous_re.comp (hp.comp (continuous_snd.sub continuous_fst.star))
  rw [continuous_iff_continuousAt]
  intro z
  have hd : Continuous (fun w => ‖modeOrbit p k hx w - modeOrbit p k hx z‖ ^ 2) := by
    simp only [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((hc.comp (continuous_id.prodMk continuous_id)).sub
      ((hc.comp (continuous_id.prodMk continuous_const)).const_mul 2)).add continuous_const
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), Real.sqrt_zero] using
    (Real.continuous_sqrt.comp hd).tendsto z

theorem Local.hasDerivAt_inner_modeOrbit (hx : Local X) (hy : Local Y) (z w : ℂ) :
    HasDerivAt (fun u => inner ℂ (modeOrbit p k hx z) (modeOrbit p k hy u))
      (inner ℂ (modeOrbit p k hx z) (Complex.I • modeOrbit p k (hy.delta_local p) w)) w := by
  simp only [inner_smul_right, inner_modeOrbit]
  simpa only [Function.comp_def, mul_one, modeSum] using
    (hx.adjoint.hasDerivAt_modeSum p k hy (w - star z)).comp w
      ((hasDerivAt_id' w).sub_const (star z))

/-- The first-order error is itself a finite combination of analytic
vectors. Cauchy--Schwarz against this error yields a norm estimate. -/
theorem Local.hasDerivAt_modeOrbit (hx : Local X) (z : ℂ) :
    HasDerivAt (modeOrbit p k hx) (Complex.I • modeOrbit p k (hx.delta_local p) z) z := by
  let f := modeOrbit p k hx
  let g := fun w => Complex.I • modeOrbit p k (hx.delta_local p) w
  have hg : Continuous g := ((hx.delta_local p).continuous_modeOrbit p k).const_smul Complex.I
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt (Metric.ball_mem_nhds (g z) hε) : {u | g u ∈ Metric.ball (g z) ε} ∈ 𝓝 z)
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  let d := f w - f z - (w-z) • g z
  change ‖d‖ ≤ ε * ‖w-z‖
  by_cases h₀ : d = 0
  · rw [h₀, norm_zero]; positivity
  have he (u : ℂ) : HasDerivAt (fun v => inner ℂ d (f v)) (inner ℂ d (g u)) u := by
    have h₁ := hx.hasDerivAt_inner_modeOrbit p k hx w u
    have h₂ := hx.hasDerivAt_inner_modeOrbit p k hx z u
    have h₃ := (hx.delta_local p).hasDerivAt_inner_modeOrbit p k hx z u
    simp only [d, f, g, inner_sub_left, inner_smul_left]
    exact (h₁.sub h₂).sub ((h₃.const_mul _).const_mul _)
  let F (u : ℂ) := inner ℂ d (f u) - (u-z) * inner ℂ d (g z)
  have hd (u : ℂ) : HasDerivAt F (inner ℂ d (g u - g z)) u := by
    rw [inner_sub_right]
    simpa only [one_mul] using! (he u).sub
      (((hasDerivAt_id' u).sub_const z).mul_const (inner ℂ d (g z)))
  have hb (u : ℂ) (hu : u ∈ Metric.ball z r) :
      ‖inner ℂ d (g u - g z)‖ ≤ ‖d‖ * ε := by
    apply (norm_inner_le_norm ..).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (h hu)).le
  have hv := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb (Metric.mem_ball_self hr) hw
  have hF : F w - F z = inner ℂ d d := by
    unfold F
    rw [sub_self, zero_mul, sub_zero, sub_right_comm]
    conv_rhs =>
      unfold d
      rw [inner_sub_right, inner_sub_right, inner_smul_right]
  rw [hF, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq, mul_assoc] at hv
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h₀)).mp hv

theorem Local.entire_modeOrbit (hx : Local X) : Differentiable ℂ (modeOrbit p k hx) :=
  fun z => (hx.hasDerivAt_modeOrbit p k z).differentiableAt

theorem Local.hasDerivAt_modeFlow (hx : Local X) (t : ℝ) :
    HasDerivAt (fun s => modeFlow p k s (vector p k (local_mem_span p hx)))
      (Complex.I • modeFlow p k t (vector p k (local_mem_span p (hx.delta_local p)))) t := by
  have h := (hx.hasDerivAt_modeOrbit p k t).scomp t Complex.ofRealCLM.hasDerivAt
  rw [← modeOrbit_zero p k hx, ← modeOrbit_zero p k (hx.delta_local p)]
  simp only [modeFlow_modeOrbit, add_zero]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using h

theorem continuous_modeFlow (u : MomentumSpace p k) : Continuous (fun t => modeFlow p k t u) := by
  have hv {a : ChainAlg} (ha : a ∈ lineSpan p) :
      Continuous (fun t => modeFlow p k t (vector p k ha)) := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨X, hx, z, rfl⟩ := ha
      change Continuous (fun t => modeFlow p k t (modeOrbit p k hx z))
      simp only [modeFlow_modeOrbit]
      exact (hx.continuous_modeOrbit p k).comp (Complex.continuous_ofReal.add continuous_const)
    | zero => simp only [vector_zero, map_zero]; exact continuous_const
    | add a b ha hb h₁ h₂ => simp only [vector_add p k ha hb, map_add]; exact h₁.add h₂
    | smul c a ha h₁ => simp only [vector_smul p k ha c, map_smul]; exact h₁.const_smul c
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨v, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp
    (Completion.denseRange_coe u) (ε/3) (by positivity)
  have ht : Continuous (fun t => modeFlow p k t (v : MomentumSpace p k)) := hv v.mem
  filter_upwards [Metric.tendsto_nhds.mp (ht.tendsto s) (ε/3) (by positivity)] with t ht'
  refine (dist_triangle _ (modeFlow p k t v) _).trans_lt ?_
  have h₁ := dist_triangle (modeFlow p k t v) (modeFlow p k s v) (modeFlow p k s u)
  rw [(modeFlow p k s).isometry.dist_eq, dist_comm (v : MomentumSpace p k) u] at h₁
  rw [(modeFlow p k t).isometry.dist_eq]
  change dist u (v : MomentumSpace p k) < ε/3 at hd
  linarith

/-- Every initial vector in the completed space has a stationary trajectory. -/
theorem modeFlow_isOrbit (u : MomentumSpace p k) : Orbit (fun t => modeFlow p k t u) :=
  ⟨continuous_modeFlow p k u, fun s => ⟨modeFlowReal p k s, fun t => modeFlow_add p k s t u⟩⟩

theorem modeOrbit_isOrbit (hx : Local X) : Orbit (fun t : ℝ => modeOrbit p k hx t) := by
  simpa only [modeFlow_modeOrbit, add_zero] using modeFlow_isOrbit p k (modeOrbit p k hx 0)

end Hubbard.Line

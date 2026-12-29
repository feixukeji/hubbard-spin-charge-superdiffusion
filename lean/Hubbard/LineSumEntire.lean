module

public import Hubbard.LineCurrentClustering
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Entire spatial sums of connected correlations

The uniform bound on each compact time disk gives convergence of the full
spatial sum, and permits termwise complex differentiation. The generator
is the same local commutator as for a single observable.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line

variable (p : Model) {X Y : Family}

/-- The connected expectation against a fixed observable, with translation
on the right, is a continuous linear functional. -/
def shiftedCov (a : ChainAlg) (x : ℤ) : ChainAlg →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun b => chainCov p a (translate x b)
       map_add' b c := by
         simp only [chainCov, map_add, mul_add]
         ring
       map_smul' z b := by
         simp only [chainCov, map_smul, mul_smul_comm, smul_sub, RingHom.id_apply]
       } : ChainAlg →ₗ[ℂ] ℂ)
    (2 * ‖a‖) (fun b => by
      change ‖chainCov p a (translate x b)‖ ≤ _
      simpa only [norm_translate] using norm_chainCov_le p a (translate x b))

theorem shiftedCov_apply (a b : ChainAlg) (x : ℤ) :
    shiftedCov p a x b = chainCov p a (translate x b) := rfl

/-- The connected correlation summed over all integer displacements. -/
def sumOrbit (hx : Local X) (hy : Local Y) (z : ℂ) : ℂ :=
  ∑' x : ℤ, chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))

theorem sumOrbit_real (hx : Local X) (hy : Local Y) (t : ℝ) :
    sumOrbit p hx hy t =
      ∑' x : ℤ, chainCov p (ofQuasi hx.quasi) (translate x (flow p t (ofQuasi hy.quasi))) := by
  rw [sumOrbit, localOrbit_real]

theorem Local.orbit_dominated (hx : Local X) (hy : Local Y) (T : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ x : ℤ, ∀ z : ℂ, ‖z‖ ≤ T →
      ‖chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))‖ ≤ g x := by
  obtain ⟨A,_,h⟩ := hx.cluster_localOrbit p hy T
  exact ⟨_,(summable_exp_int (xi_pos p)).mul_left A,h⟩

theorem Local.summable_chainCov_orbit (hx : Local X) (hy : Local Y) (z : ℂ) :
    Summable (fun x : ℤ => chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))) := by
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy ‖z‖
  exact Summable.of_norm_bounded hg (fun x => h x z le_rfl)

theorem Local.summable_chainCov_flow (hx : Local X) (hy : Local Y) (t : ℝ) :
    Summable (fun x : ℤ =>
      chainCov p (ofQuasi hx.quasi) (translate x (flow p t (ofQuasi hy.quasi)))) := by
  rw [← localOrbit_real]
  exact hx.summable_chainCov_orbit p hy t

theorem Local.uniform_sumOrbit (hx : Local X) (hy : Local Y) (T : ℝ) :
    TendstoUniformlyOn (fun s : Finset ℤ => fun z : ℂ =>
      ∑ x ∈ s, chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z)))
      (sumOrbit p hx hy) atTop {z | ‖z‖ ≤ T} := by
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy T
  exact tendstoUniformlyOn_tsum (f := fun x z =>
    chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))) hg h

theorem Local.hasDerivAt_chainCov_orbit (hx : Local X) (hy : Local Y) (x : ℤ) (z : ℂ) :
    HasDerivAt (fun w => chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy w)))
      (Complex.I * chainCov p (ofQuasi hx.quasi)
        (translate x (localOrbit p (hy.delta_local p) z))) z := by
  have h := (shiftedCov p (ofQuasi hx.quasi) x).hasFDerivAt.comp_hasDerivAt z
    (hy.hasDerivAt_localOrbit p z)
  rw [map_smul, smul_eq_mul] at h
  exact h

theorem Local.entire_sumOrbit (hx : Local X) (hy : Local Y) :
    Differentiable ℂ (sumOrbit p hx hy) := by
  intro z
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy (‖z‖+1)
  have hu : IsOpen {w : ℂ | ‖w‖ < ‖z‖+1} := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (fun x w _ => (hx.hasDerivAt_chainCov_orbit p hy x w).differentiableAt.differentiableWithinAt)
    hu (fun x w hw => h x w (le_of_lt hw))
  exact hd.differentiableAt (hu.mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))

/-- The derivative of the spatial sum is the sum with the microscopic
commutator in the second argument, multiplied by the physical-time factor. -/
theorem Local.hasDerivAt_sumOrbit (hx : Local X) (hy : Local Y) (z : ℂ) :
    HasDerivAt (sumOrbit p hx hy) (Complex.I * sumOrbit p hx (hy.delta_local p) z) z := by
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy (‖z‖+1)
  have hu : IsOpen {w : ℂ | ‖w‖ < ‖z‖+1} := isOpen_lt continuous_norm continuous_const
  have hs := Complex.hasSum_deriv_of_summable_norm hg
    (fun x w _ => (hx.hasDerivAt_chainCov_orbit p hy x w).differentiableAt.differentiableWithinAt)
    hu (fun x w hw => h x w (le_of_lt hw)) (show ‖z‖ < ‖z‖+1 by linarith)
  have he : HasSum (fun x => deriv
      (fun w => chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy w))) z)
      (Complex.I * sumOrbit p hx (hy.delta_local p) z) := by
    refine ((hx.summable_chainCov_orbit p (hy.delta_local p) z).hasSum.mul_left
      Complex.I).congr_fun ?_
    intro x
    exact (hx.hasDerivAt_chainCov_orbit p hy x z).deriv
  exact ((hx.entire_sumOrbit p hy) z).hasDerivAt.congr_deriv (hs.unique he)

theorem Local.continuous_sum_flow (hx : Local X) (hy : Local Y) :
    Continuous (fun t : ℝ => ∑' x : ℤ,
      chainCov p (ofQuasi hx.quasi) (translate x (flow p t (ofQuasi hy.quasi)))) := by
  simpa only [Function.comp_def, sumOrbit_real] using
    (hx.entire_sumOrbit p hy).continuous.comp Complex.continuous_ofReal

theorem Local.hasDerivAt_sum_flow (hx : Local X) (hy : Local Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' x : ℤ,
      chainCov p (ofQuasi hx.quasi) (translate x (flow p s (ofQuasi hy.quasi))))
      (Complex.I * ∑' x : ℤ, chainCov p (ofQuasi hx.quasi)
        (translate x (flow p t (ofQuasi (hy.delta_local p).quasi)))) t := by
  simpa only [sumOrbit_real] using (hx.hasDerivAt_sumOrbit p hy t).comp_ofReal

end Hubbard.Line

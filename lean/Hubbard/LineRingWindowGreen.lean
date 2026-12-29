module

public import Hubbard.LineRingWindowShift

/-!
# Green–Kubo on the actual even ring

The weighted finite matrix space uses the unnormalized trace. Its
partition factor is kept explicitly through the integration. Dividing by
that positive factor yields the norm of the matrix integral in the
normalized periodic Gibbs state.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) (q : Channel) (n : ℕ)

abbrev Space := GibbsSpace (Finset (Fin (2*n) × Spin)) p.β (ringH p (2*n)) (ring_self p _)

def read : Space p n ≃ₗ[ℂ] Chain.Space (2*n) :=
  GibbsSpace.valEquiv p.β (ringH p (2*n)) (ring_self p _)

def partitionRe := (partition p.β (ringH p (2*n))).re

theorem partitionRe_pos : 0 < partitionRe p n := partition_re_pos (ring_self p _) p.β

theorem space_inner (a b : Space p n) :
    inner ℂ a b = thermalInnerC p.β (ringH p (2*n)) (read p n a) (read p n b) := by
  let _ : SeminormedAddCommGroup (Chain.Space (2*n)) :=
    gibbsSeminormed p.β (ringH p (2*n)) (ring_self p _)
  let _ : InnerProductSpace ℂ (Chain.Space (2*n)) :=
    gibbsInnerSpace p.β (ringH p (2*n)) (ring_self p _)
  change inner ℂ (read p n a) (read p n b) = _
  exact (thermalInnerC_eq_inner _ (ring_self p _) _ _ _).symm

theorem space_real (a b : Space p n) :
    inner ℝ a b = partitionRe p n * (ringExpect p (star (read p n a) * read p n b)).re := by
  have h : thermalInnerC p.β (ringH p (2*n)) (read p n a) (read p n b) =
      partition p.β (ringH p (2*n)) * ringExpect p (star (read p n a) * read p n b) := by
    rw [ringExpect,gibbs,mul_div_cancel₀ _ (partition_ne_zero (ring_self p _) _)]
    rfl
  rw [real_inner_eq_re_inner ℂ]
  change (inner ℂ a b).re = _
  rw [space_inner,h,Complex.mul_re,
    partition_real (ring_self p _) _,zero_mul,sub_zero]
  rfl

theorem space_norm (a : Space p n) :
    ‖a‖^2 = partitionRe p n * ringNorm p (read p n a)^2 := by
  have h := space_real p n a a
  rw [real_inner_self_eq_norm_sq] at h
  have hpos := partitionRe_pos p n
  have hm := nonneg_of_mul_nonneg_right (h ▸ sq_nonneg ‖a‖) hpos
  rw [ringNorm,Real.sq_sqrt hm,h]

def orbitVec := gibbsTrajectory p.β (ringH p (2*n)) (ring_self p _) ((read p n).symm (total q n))

theorem orbitVec_orbit : Orbit (orbitVec p q n) :=
  finiteGibbsOrbit _ _ _ _

theorem orbitVec_read (t : ℝ) :
    read p n (orbitVec p q n t) = evolve t (ringH p (2*n)) (total q n) := by
  rw [orbitVec,read,gibbsTrajectory,gibbsEvolveLinear_apply,LinearEquiv.apply_symm_apply]

def integratedTotal (t : ℝ) : Chain.Space (2*n) :=
  ∫ s in (0:ℝ)..t, evolve s (ringH p (2*n)) (total q n)

theorem integrated_read (t : ℝ) :
    read p n (integrated (orbitVec p q n) t) = integratedTotal p q n t := by
  let L := (read p n).toLinearMap.toContinuousLinearMap
  have h := L.intervalIntegral_comp_comm
    ((orbitVec_orbit p q n).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  unfold integratedTotal
  simp_rw [← orbitVec_read p q n]
  exact h.symm

def ringCorr (t : ℝ) := (corr p.β t (ringH p (2*n)) (total q n) (total q n)).re

theorem orbitVec_corr (t : ℝ) :
    Hubbard.correlation (orbitVec p q n) t = partitionRe p n * ringCorr p q n t := by
  rw [Hubbard.correlation,space_real,orbitVec_read,orbitVec_read,evolve_zero,total_self]
  rfl

theorem ringCorr_continuous : Continuous (ringCorr p q n) := by
  have h := (orbitVec_orbit p q n).correlation_continuous
  have he : ringCorr p q n =
      fun s => (partitionRe p n)⁻¹ * Hubbard.correlation (orbitVec p q n) s := by
    funext t
    rw [orbitVec_corr,inv_mul_cancel_left₀ (partitionRe_pos p n).ne']
  rw [he]
  exact continuous_const.mul h

theorem dbl_scale (f : ℝ → ℝ) (c t : ℝ) :
    dbl (fun s => c * f s) t = c * dbl f t := by
  have he : (fun s => s * (c * f s)) = fun s => c * (s * f s) := by
    funext s
    ring
  rw [dbl,dbl,he,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem green_kubo (t : ℝ) :
    ringNorm p (integratedTotal p q n t)^2 = 2 * dbl (ringCorr p q n) t := by
  have h := (orbitVec_orbit p q n).green_kubo t
  have he : Hubbard.correlation (orbitVec p q n) =
      fun s => partitionRe p n * ringCorr p q n s := funext (orbitVec_corr p q n)
  rw [space_norm,integrated_read,he,dbl_scale,mul_left_comm (2:ℝ)] at h
  exact mul_left_cancel₀ (partitionRe_pos p n).ne' h

def perSiteCorr (t : ℝ) := ((2*n:ℕ):ℝ)⁻¹ * ringCorr p q n t

theorem continuous_perSiteCorr : Continuous (perSiteCorr p q n) :=
  continuous_const.mul (ringCorr_continuous p q n)

theorem green_kubo_per_site (t : ℝ) :
    ((2*n:ℕ):ℝ)⁻¹ * ringNorm p (integratedTotal p q n t)^2 =
      2 * dbl (perSiteCorr p q n) t := by
  unfold perSiteCorr
  rw [green_kubo,dbl_scale,mul_left_comm]

theorem perSiteCorr_eq [NeZero n] (t : ℝ) :
    perSiteCorr p q n t = (∑ x ∈ offsets n, displacement p q n x t).re := by
  have hn : ((2*n:ℕ):ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (2*n))
  rw [perSiteCorr,ringCorr,total_corr,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,inv_mul_cancel_left₀ hn]

end Hubbard.Line.RingWindow

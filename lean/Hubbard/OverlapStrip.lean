module

public import Hubbard.OverlapWeight
public import Hubbard.LineStripComparison

/-!
# Comparison of the imaginary-time averages of two local tests
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace Hubbard.Line.Overlap

variable (p : Model) {X Y Z : Family}

theorem reverse_norm (hx : Local X) (hy : Local Y)
    (hs : IsSelfAdjoint (ofQuasi hx.quasi)) (ht : IsSelfAdjoint (ofQuasi hy.quasi)) (t : ℝ) :
    ‖sumOrbit p hy hx (-(t:ℂ))‖ = ‖sumOrbit p hx hy t‖ := by
  have h := inner_local_real p hx hy (z := 1) (by rw [one_smul]; exact hs) t
  have k := inner_local_real p hy hx (z := 1) (by rw [one_smul]; exact ht) (-t)
  rw [one_mul] at h k
  rw [← Complex.ofReal_neg,← k,← h,
    ← (modeFlow p 0 t).inner_map_map _ (modeFlow p 0 (-t) _),
    ← modeFlow_add,add_neg_cancel,modeFlow_zero,norm_inner_symm]

theorem sumOrbit_sub_right (hx : Local X) (hy : Local Y) (hz : Local Z) :
    sumOrbit p hx (hy.sub hz) = sumOrbit p hx hy - sumOrbit p hx hz := by
  funext z
  rw [Pi.sub_apply,sumOrbit,sumOrbit,sumOrbit,← (hx.summable_chainCov_orbit p hy z).tsum_sub
    (hx.summable_chainCov_orbit p hz z)]
  refine tsum_congr fun i => ?_
  have he : localOrbit p (hy.sub hz) z = localOrbit p hy z - localOrbit p hz z := by
    rw [localOrbit,localOrbit,localOrbit,expOrbit,expOrbit,expOrbit,← ofQuasi_sub]
    exact ofQuasi_congr _ _ (Eventually.of_forall fun n => by
      simp only [act,Line.conj,Pi.sub_apply,mul_sub,sub_mul])
  rw [he,map_sub,chainCov,chainCov,chainCov,mul_sub,map_sub,map_sub,mul_sub]
  ring

theorem strip_diff (hb : 0 < p.β) (hx : Local X) (hy : Local Y) (hz : Local Z)
    (hs : IsSelfAdjoint (ofQuasi hx.quasi)) (ht : IsSelfAdjoint (ofQuasi hy.quasi))
    (hr : IsSelfAdjoint (ofQuasi hz.quasi)) (a : ℝ) {M : ℝ}
    (hm : ∀ t : ℝ, Real.exp (-(a*t)^2) * ‖sumOrbit p hx hy t - sumOrbit p hx hz t‖ ≤ M) :
    |stripAverage p.β (sumOrbit p hx hy) 0 - stripAverage p.β (sumOrbit p hx hz) 0| ≤
      Real.exp ((a*p.β)^2) * M := by
  have hd : IsSelfAdjoint (ofQuasi (hy.sub hz).quasi) := by
    rw [ofQuasi_sub hy.quasi hz.quasi]
    exact ht.sub hr
  have hk (t : ℝ) : Real.exp (-(a*t)^2) * ‖sumOrbit p hx (hy.sub hz) t‖ ≤ M := by
    rw [sumOrbit_sub_right,Pi.sub_apply]; exact hm t
  let F := fun {W : Family} (hw : Local W) (u : ℝ) =>
    (sumOrbit p hx hw (u * Complex.I)).re
  have hc {W : Family} (hw : Local W) : Continuous (F hw) :=
    Complex.continuous_re.comp ((hx.entire_sumOrbit p hw).continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have h (u : ℝ) (hu : u ∈ Set.uIoc 0 p.β) :
      ‖F hy u - F hz u‖ ≤ Real.exp ((a*p.β)^2) * M := by
    rw [Set.uIoc_of_le hb.le] at hu
    have H := strip_bound (sumOrbit_strip p hb hx (hy.sub hz)) hb a
      (reverse_norm p hx (hy.sub hz) hs hd) hk (Set.Ioc_subset_Icc_self hu)
    rw [sumOrbit_sub_right,Pi.sub_apply] at H
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans H
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [intervalIntegral.integral_sub ((hc hy).intervalIntegrable _ _)
    ((hc hz).intervalIntegrable _ _),sub_zero,abs_of_pos hb,Real.norm_eq_abs] at hi
  simp only [stripAverage,Complex.ofReal_zero,zero_add,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hb)]
  rw [← div_eq_inv_mul,div_le_iff₀ hb]
  exact hi

end Hubbard.Line.Overlap

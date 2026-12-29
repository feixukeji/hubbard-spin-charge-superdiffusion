module

public import Hubbard.LineYangianDuhamel
public import Hubbard.LineDuhamelLimit

/-!
# Finite matrix Duhamel products and the Yangian limit

The three operations are taken in order. First enlarge the Gibbs box at
fixed cutoff and displacement. Sum the resulting absolutely summable
displacement series. Finally remove the Yangian cutoff. No interchange
between the box limit and the cutoff limit is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Hubbard.Line

variable (p : Model) {X Y : Family}

def localPairOrbit (hx : Local X) (hy : Local Y) (x : ℤ) (z : ℂ) : ℂ :=
  chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))

theorem continuous_localPairOrbit (hx : Local X) (hy : Local Y) (x : ℤ) :
    Continuous (localPairOrbit p hx hy x) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hx.hasDerivAt_chainCov_orbit p hy x z).continuousAt

theorem hasSum_stripAverage (hβ : 0 < p.β) (hx : Local X) (hy : Local Y) (t : ℝ) :
    HasSum (fun x : ℤ => stripAverage p.β (localPairOrbit p hx hy x) t)
      (stripAverage p.β (sumOrbit p hx hy) t) := by
  obtain ⟨g,hg,h⟩ := hx.orbit_dominated p hy (|t|+p.β)
  have hi : HasSum (fun x : ℤ =>
      ∫ u in (0:ℝ)..p.β, (localPairOrbit p hx hy x (t + u * Complex.I)).re)
      (∫ u in (0:ℝ)..p.β, (sumOrbit p hx hy (t + u * Complex.I)).re) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun x _ => g x) ?_ ?_ ?_ intervalIntegrable_const ?_
    · exact fun x => (Complex.continuous_re.comp
        ((continuous_localPairOrbit p hx hy x).comp
          (show Continuous (fun u : ℝ => (t:ℂ) + u * Complex.I) by fun_prop))).aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun u hu => ?_
      rw [Set.uIoc_of_le hβ.le] at hu
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans (h x _ ?_)
      refine (norm_add_le _ _).trans ?_
      simpa only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hu.1,mul_one] using add_le_add_right hu.2 |t|
    · exact Eventually.of_forall fun _ _ => hg
    · refine Eventually.of_forall fun u _ => ?_
      have hs := hx.summable_chainCov_orbit p hy (t + u * Complex.I)
      rw [sumOrbit,Complex.re_tsum hs]
      exact (Summable.of_norm_bounded hs.norm fun x => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _).hasSum
  exact hi.mul_left _

theorem correlation_current_local (q : Channel) (hy : Local Y) (x : ℤ) :
    correlation p Y (currentAt q (-x)) =
      localPairOrbit p (currentAt_local q 0) hy x := by
  funext z
  have h := chainCov_translate_pair p (currentOp q 0) (localOrbit p hy z) (-x) 0
  rw [translate_currentOp,zero_add,translate_zero,zero_sub,neg_neg] at h
  change chainCov p (currentOp q (-x)) (localOrbit p hy z) = _ at h
  change _ = chainCov p (currentOp q 0) (translate x (localOrbit p hy z))
  rw [← h,chainCov,state_currentOp,zero_mul,sub_zero,currentOp,localOrbit,expOrbit,
    ← ofQuasi_mul,state_ofQuasi]
  rfl

theorem localDuhamel_limit (q : Channel) (hβ : 0 < p.β) (hy : Local Y) (x : ℤ) (t : ℝ) :
    Tendsto (fun n => (boxDuhamel p Y (currentAt q (-x)) t n).re) atTop
      (𝓝 (stripAverage p.β (localPairOrbit p (currentAt_local q 0) hy x) t)) := by
  let F := localPairOrbit p (currentAt_local q 0) hy x
  have ht := hy.quasi.duhamel_limit p hβ (currentAt_local q (-x)).quasi t
  rw [correlation_current_local p q hy x] at ht
  have hi : IntervalIntegrable (fun u : ℝ => F (t + u * Complex.I)) volume 0 p.β :=
    ((continuous_localPairOrbit p _ _ _).comp
      (show Continuous (fun u : ℝ => (t:ℂ) + u * Complex.I) by fun_prop)).intervalIntegrable _ _
  have he : (∫ u in (0:ℝ)..p.β, (F (t + u * Complex.I)).re) =
      (∫ u in (0:ℝ)..p.β, F (t + u * Complex.I)).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  change Tendsto _ _ (𝓝 (stripAverage p.β F t))
  rw [stripAverage,he]
  simpa only [Function.comp_def,← Complex.ofReal_inv,Complex.re_ofReal_mul] using hr

theorem hasSum_boxDuhamel (q : Channel) (hβ : 0 < p.β) (hy : Local Y) (t : ℝ) :
    HasSum (fun x : ℤ => limUnder atTop (fun n =>
      (boxDuhamel p Y (currentAt q (-x)) t n).re))
      (stripAverage p.β (sumOrbit p (currentAt_local q 0) hy) t) :=
  (hasSum_stripAverage p hβ (currentAt_local q 0) hy t).congr_fun fun x =>
    (localDuhamel_limit p q hβ hy x t).limUnder_eq

theorem cutY_matrix_duhamel_limit (hβ : 0 < p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    Tendsto (fun R => ∑' x : ℤ, limUnder atTop (fun n =>
      (boxDuhamel p (cutYAt p R) (currentAt .spin (-x)) 0 n).re))
      atTop (𝓝 (ordinaryEdge p)) :=
  (cutY_duhamel_limit p hβ hf hU).congr fun R =>
    (hasSum_boxDuhamel p .spin hβ (cutYAt_local p R) 0).tsum_eq.symm

end Hubbard.Line

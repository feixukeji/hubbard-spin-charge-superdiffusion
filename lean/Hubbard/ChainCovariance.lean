module

public import Hubbard.ChainTranslation
public import Hubbard.LineShiftDynamics
public import Hubbard.LineFlow

/-!
# Spatial covariance of the infinite Hubbard chain

Both covariance laws hold on the separated completion, with no dependence
on a particular choice of local representatives.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line
variable (p : Model) {a : ℤ} {X Y : Family}

@[simp] theorem state_translate (a : ℤ) (x : ChainAlg) :
    state p (translate a x) = state p x := by
  refine translate_induction_on (a := a) (P := fun u v => state p v = state p u) x ?_ ?_
  · exact isClosed_eq ((state p).continuous.comp continuous_snd)
      ((state p).continuous.comp continuous_fst)
  · intro X Y h hx hy
    rw [state_ofQuasi, state_ofQuasi]
    exact (h.omega_eq p hx hy).symm

theorem translate_act (h : Translates a X Y) (hx : Local X) (hy : Local Y) (z : ℂ) :
    translate a (ofQuasi (hx.act_quasi p z)) = ofQuasi (hy.act_quasi p z) := by
  refine tendsto_nhds_unique
    (((continuous_translate a).continuousAt.tendsto.comp
      (tendsto_ofQuasi_window p z 0 hx)).congr ?_)
    (tendsto_ofQuasi_window p z (0+a) hy)
  intro r
  exact translate_ofQuasi (h.conj_window p z 0 r) (hx.conj p z _) (hy.conj p z _)

theorem translate_flow (a : ℤ) (t : ℝ) (x : ChainAlg) :
    translate a (flow p t x) = flow p t (translate a x) := by
  refine translate_induction_on (a := a)
    (P := fun u v => translate a (flow p t u) = flow p t v) x ?_ ?_
  · have hc := (flow_isometry p t).continuous
    exact isClosed_eq ((continuous_translate a).comp (hc.comp continuous_fst))
      (hc.comp continuous_snd)
  · intro X Y h hx hy
    rw [flow_ofQuasi, flow_ofQuasi]
    exact translate_act p h hx hy (Complex.I * (t:ℂ))

theorem state_translate_mul_flow (a : ℤ) (t : ℝ) (x y : ChainAlg) :
    state p (translate a x * flow p t (translate a y)) = state p (x * flow p t y) := by
  rw [← translate_flow, ← map_mul, state_translate]

end Hubbard.Line

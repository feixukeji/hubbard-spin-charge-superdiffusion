module

public import Hubbard.LineBandDynamic

/-!
# Band-product bounds for the generator and the time average

The local observables have support in the radius-one interval. The
time-dependent bound uses a small-momentum estimate only for the integrated
first factor. The second factor is controlled by stationarity.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace Real

variable {p : Model} {A B : ChainAlg} {D : Finset ℤ} {v : ℤ → ℂ}
  {R : ℕ} {t C W : ℝ}

theorem band_estimate (hv : ∀ i ∉ D, v i = 0)
    (hs : ∀ r ∈ D, ∀ s ∈ D, (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0))
    (hg : ∀ r ∈ D, R ≤ r.natAbs) (hr : 36 ≤ R)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ))
    (ha : A ∈ evenAlg annihilate (around 0 1)) (ha0 : state p A = 0) (hna : ‖A‖ ≤ 2)
    (hb : B ∈ evenAlg annihilate (around 0 1)) (hb0 : state p B = 0) (hnb : ‖B‖ ≤ 2)
    (hx : ∀ k, momentumNorm p k (∫ s in (0:ℝ)..t, flow p s A) ≤
      C * (1 + (R:ℝ) * |k|) * W) :
    momentumNorm p 0 (bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B))^2 ≤
      2*(C*W*bandLocal p)^2*((∑ i ∈ D, ‖v i‖^2) +
        (R:ℝ)^2*((π/2)^2*∑ i ∈ diffBand D, ‖v (i+1) - v i‖^2)) +
        (∑ i ∈ D, ‖v i‖)^2 * (bandRate p ^ R * bandMass p * (800*(4*(1+|t|))^4)) := by
  have hX := BandApprox.of_integral ha ha0 hna t
  have hY := BandApprox.of_flow hb hb0 hnb t
  have he := (abs_le.mp (hX.factor hY v hs hg hr ht)).2
  have hm := band_main_bound hv hX.summable hY.summable hx (bandLocal_flow_le p hb hnb t)
  rw [add_comm]
  exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl hm)

theorem band_estimate_static (v : ℤ → ℂ)
    (hs : ∀ r ∈ D, ∀ s ∈ D, (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0))
    (hg : ∀ r ∈ D, R ≤ r.natAbs) (hr : 36 ≤ R)
    (ha : A ∈ evenAlg annihilate (around 0 1)) (ha0 : state p A = 0) (hna : ‖A‖ ≤ 2)
    (hb : B ∈ evenAlg annihilate (around 0 1)) (hb0 : state p B = 0) (hnb : ‖B‖ ≤ 2) :
    momentumNorm p 0 (bandProduct D v A B)^2 ≤
      bandLocal p ^ 4 * (∑ i ∈ D, ‖v i‖^2) +
        (∑ i ∈ D, ‖v i‖)^2 * (bandRate p ^ R * bandMass p * (800*4^4)) := by
  have hX := BandApprox.of_local ha ha0 hna
  have hY := BandApprox.of_local hb hb0 hnb
  have he := (abs_le.mp (hX.factor hY v hs hg hr (by simp))).2
  have hm := band_main_static D v hX.summable hY.summable
    (bandLocal_le p ha hna) (bandLocal_le p hb hnb)
  rw [add_comm]
  exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl hm)

end Hubbard.Line
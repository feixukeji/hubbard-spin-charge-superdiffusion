module

public import Hubbard.SectorJensenLocal

/-!
# Extension of the projected thermodynamic limit to quasi-local families

At a fixed length the conditioned state is a contractive functional,
uniformly in the sector probability. An even-ring family is compared to
the same local CAR polynomial as its representative in the centred box.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Line

variable {p : Model} {L : ℕ} {X : Family}
  {P A : (n : ℕ) → Chain.Space (2*n)}

theorem conditioned_dist {Q : Chain.Space L} (h : Projection (ringH p L) Q)
    (hp : 0 < (ringExpect p Q).re) (Y Z : Chain.Space L) :
    dist (conditioned p Q Y) (conditioned p Q Z) ≤ ‖Y-Z‖ := by
  let g := functional h (RingWindow.ring_self p L) p.β
  let f : Chain.Space L →L[ℂ] ℂ := g.toLinearMap.toContinuousLinearMap
  have hm : Monotone f := g.monotone'
  have hn : (‖f‖ : ℂ) = 1 :=
    (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hm).trans (Sector.expect_one hp)
  have he : ‖f‖ = 1 := by simpa using congrArg Complex.re hn
  change dist (f Y) (f Z) ≤ _
  rw [dist_eq_norm_sub,← map_sub]
  simpa only [he,one_mul] using f.le_opNorm (Y-Z)

def Admissible (p : Model) (P : (n : ℕ) → Chain.Space (2*n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ _hn : NeZero n, IsSector p (P n) ∧
    flip (2*n) (P n) = P n ∧ c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re

theorem Admissible.local_limit (hs : Admissible p P) (hx : Local X) :
    Tendsto (fun n => conditioned p (P n) (evenRead (X n))) atTop
      (𝓝 (state p (ofQuasi hx.quasi))) := by
  obtain ⟨_,hc,hp⟩ := hs
  exact local_limit_of_probability hx hc hp

theorem Admissible.contractive (hs : Admissible p P) :
    ∀ᶠ n : ℕ in atTop, ∀ Y Z : Chain.Space (2*n),
      dist (conditioned p (P n) Y) (conditioned p (P n) Z) ≤ ‖Y-Z‖ := by
  obtain ⟨_,hc,hp⟩ := hs
  filter_upwards [hp] with n hn
  obtain ⟨_,h,_,hp⟩ := hn
  exact conditioned_dist h.toProjection (lt_of_lt_of_le (by positivity) hp)

theorem Admissible.quasi_limit (hs : Admissible p P) (hx : Quasi X)
    (ha : ∀ᶠ n : ℕ in atTop, EvenMatches (A n) (X n)) :
    Tendsto (fun n => conditioned p (P n) (A n)) atTop (𝓝 (state p (ofQuasi hx))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y,hy,hy'⟩ := hx (ε/3) (by positivity)
  have hxy : dist (state p (ofQuasi hy.quasi)) (state p (ofQuasi hx)) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm_sub,← map_sub,← ofQuasi_sub]
    exact (norm_state_apply_le _ _).trans
      (le_of_tendsto (hx.sub hy.quasi).tendsto_norm_ofQuasi hy')
  have ht := Metric.tendsto_nhds.mp (hs.local_limit hy) (ε/3) (by positivity)
  filter_upwards [ha,hy.evenRead_eventually,hy',hs.contractive,ht] with n hn hY hb hC ht'
  have hh := hC (A n) (evenRead (Y n))
  rw [evenMatches_norm_eq (hn.sub hY)] at hh
  exact (dist_triangle _ (conditioned p (P n) (evenRead (Y n))) _).trans_lt
    ((add_le_add (hh.trans hb) (dist_triangle _ (state p (ofQuasi hy.quasi)) _)).trans_lt
      (by linarith))

end Hubbard.Sector

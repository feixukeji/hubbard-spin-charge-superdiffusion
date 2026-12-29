module

public import Hubbard.LineLengthEmbedding
public import Hubbard.LineSeamKMS
public import Hubbard.LineFlow
import Mathlib.Tactic.Linarith

/-!
# Operator-norm limits along all physical chain lengths

For a local observable, one truncation radius works on the entire time
window. The seam estimate then treats both parities and both boundary
conditions. Real-time isometry extends the limit to every norm-convergent
family of finite matrices.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock

variable (p : Model) (periodic : Bool)
  {A : ChainAlg} {X : (L : ℕ) → Chain.Space L} {Y B : Family}

theorem lengthH_self (L : ℕ) : star (lengthH p periodic L) = lengthH p periodic L := by
  cases periodic <;> exact (car_chain L).hamiltonian_selfAdjoint _ _ _ _ _

/-- The Gibbs limit depends only on the norm limit of the embedded matrices. -/
theorem Represents.expectation (hx : Represents X A) :
    Tendsto (fun L => Thermal.gibbs p.β (lengthH p periodic L) (X L)) atTop
      (𝓝 (state p A)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Represents.iff_approximation.mp hx).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (physical_expectation p periodic A) _ (half_pos hε)] with L hL h
  have hd := norm_trace_div_le (Thermal.boltzmann_posDef (lengthH_self p periodic L) p.β)
    (X L - physicalRead A L)
  rw [mul_sub, Matrix.trace_sub, sub_div] at hd
  refine (dist_triangle _ (Thermal.gibbs p.β (lengthH p periodic L) (physicalRead A L)) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add (hd.trans_lt hL) h).trans_eq (add_halves ε)

private theorem Local.seam_evolve_uniform (hy : Local Y)
    (hb : ∀ᶠ n in atTop, IsSeam p (B n)) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (-T) T,
      dist (flow p t (ofQuasi hy.quasi))
        (boxEmbed n (seamAct p (B n) (Complex.I * t) (Y n))) < ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨m, hm⟩ := (show Local Y from hy)
  obtain ⟨r, hr⟩ := hm.act_approx p T hδ
  filter_upwards [hy.seamAct_approx p hb T hδ, eventually_ge_atTop (m+r+1)] with n hs hn t ht
  let z := Complex.I * (t : ℂ)
  have hz : ‖z‖ ≤ T := by simpa [z] using (abs_le.mpr ht : |t| ≤ T)
  let Z : Family := fun k => Line.conj p z k (box (m+r)) (Y k)
  have hZ : LocalAt (m+r+1) Z := hm.conj_box p z r
  -- The truncated family is already exact in the embedded algebra at radius n.
  have hd : dist (boxEmbed n (Z n)) (flow p t (ofQuasi hy.quasi)) ≤ ε/4 := by
    rw [dist_comm, flow_ofQuasi, hZ.boxEmbed_eq hn, dist_eq_norm, ← ofQuasi_sub]
    exact le_of_tendsto (Quasi.tendsto_norm_ofQuasi _)
      ((eventually_ge_atTop m).mono fun k hk => hr k hk z hz)
  rw [dist_comm]
  refine (dist_triangle4 _ (boxEmbed n (act p z Y n)) (boxEmbed n (Z n)) _).trans_lt ?_
  rw [(boxEmbed_isometry n).dist_eq, (boxEmbed_isometry n).dist_eq, dist_eq_norm, dist_eq_norm]
  exact (add_le_add (add_le_add (hs z hz) (hr n (by omega) z hz)) hd).trans_lt (by linarith)

private theorem Local.length_evolve_uniform (hy : Local Y) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ t ∈ Set.Icc (-T) T,
      dist (flow p t (ofQuasi hy.quasi))
        (lengthEmbed L (Thermal.evolve t (lengthH p periodic L) (readAtLength Y L))) < ε := by
  refine length_eventually ?_ ?_
  · have he : ∀ᶠ n in atTop, IsSeam p (evenEnd p periodic n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      cases periodic
      · exact evenOpenSeam_isSeam p hn
      · exact evenSeam_isSeam p hn
    filter_upwards [hy.seam_evolve_uniform p he T hε, hy.evenRead_eventually,
      eventually_gt_atTop (0 : ℕ)] with n hu hY hn t ht
    have hk := (lengthH_even p periodic hn).smul (Complex.I * (t : ℂ))
    rw [lengthEmbed_even, readAtLength_even, StarAlgHom.comp_apply, Thermal.evolve, neg_mul,
      neg_smul, evenInclusion_eq ((hk.exp.mul hY).mul hk.neg.exp)]
    exact hu t ht
  · have ho : ∀ᶠ n in atTop, IsSeam p (oddEnd periodic n) := by
      apply Eventually.of_forall
      intro n
      cases periodic
      · exact zero_isSeam p n
      · exact oddSeam_isSeam p n
    filter_upwards [hy.seam_evolve_uniform p ho T hε] with n hu t ht
    rw [lengthEmbed_odd, readAtLength_odd, lengthH_odd, Thermal.evolve, neg_mul, neg_smul]
    exact hu t ht

/-- Operator-norm convergence of the physical dynamics, uniform on each time window. -/
theorem Represents.evolve_uniform (hx : Represents X A) (T : ℝ) :
    TendstoUniformlyOn
      (fun L t => lengthEmbed L (Thermal.evolve t (lengthH p periodic L) (X L)))
      (fun t => flow p t A) atTop (Set.Icc (-T) T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨_, ⟨Y, hy, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (dense_local A) _ hδ
  have hY : Represents (readAtLength Y) (ofQuasi hy.quasi) :=
    hy.interiorRead.lengthEmbed_limit hy.quasi
  have ha : ‖A - ofQuasi hy.quasi‖ < ε/3 := by rwa [← dist_eq_norm]
  filter_upwards [(hx.dist hY).eventually (gt_mem_nhds ha),
    hy.length_evolve_uniform p periodic T hδ] with L hL hu t ht
  let E := Thermal.evolve t (lengthH p periodic L)
  have he : Dist.dist (lengthEmbed L (E (readAtLength Y L))) (lengthEmbed L (E (X L))) < ε/3 := by
    unfold E
    rw [dist_comm, (lengthEmbed_isometry L).dist_eq, dist_eq_norm,
      Thermal.norm_evolve_sub_eq _ _ (lengthH_self p periodic L)]
    exact hL
  refine (dist_triangle4 _ (flow p t (ofQuasi hy.quasi))
    (lengthEmbed L (E (readAtLength Y L))) _).trans_lt ?_
  rw [dist_flow]
  exact (add_lt_add (add_lt_add hd (hu t ht)) he).trans_eq
    (show ε/3 + ε/3 + ε/3 = ε by linarith)

theorem Represents.evolve (hx : Represents X A) (t : ℝ) :
    Represents (fun L => Thermal.evolve t (lengthH p periodic L) (X L)) (flow p t A) :=
  (hx.evolve_uniform p periodic |t|).tendsto_at (Set.mem_Icc.mpr (abs_le.mp le_rfl))

end Hubbard.Line

module

public import Hubbard.LineKMS
public import Hubbard.LineFlow
public import Hubbard.LineState
import Mathlib.Topology.Sequences

/-!
# The KMS condition on the full CAR algebra

The real-time group preserves the infinite Gibbs state. The two boundary
correlations are uniformly continuous in the observables, uniformly over
the entire time axis. Density of local observables and the strip principle
therefore give a bounded holomorphic interpolation for every pair in the
completed algebra.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace

namespace Hubbard.Line
variable (p : Model)

@[simp] theorem state_invariant (t : ℝ) (x : ChainAlg) :
    state p (flow p t x) = state p x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((state p).continuous.comp (flow_isometry p t).continuous) (state p).continuous
  | ih x =>
    rw [← ofQuasi_rep x, flow_ofQuasi, state_ofQuasi, state_ofQuasi]
    exact omega_invariant p t x.quasi

theorem dist_state_mul_le (x y a b : ChainAlg) :
    dist (state p (x*y)) (state p (a*b)) ≤ dist x a * ‖y‖ + ‖a‖ * dist y b := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
  apply (norm_state_apply_le p _).trans
  rw [show x*y - a*b = (x-a)*y + a*(y-b) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Approximation of each boundary, uniformly over all real times. -/
theorem uniform_state_mul_flow {A B : ℕ → ChainAlg} {x y : ChainAlg}
    (ha : Tendsto A atTop (𝓝 x)) (hb : Tendsto B atTop (𝓝 y)) (s t : ℝ → ℝ) :
    TendstoUniformly (fun n r => state p (flow p (s r) (A n) * flow p (t r) (B n)))
      (fun r => state p (flow p (s r) x * flow p (t r) y)) atTop := by
  have h : Tendsto (fun n => dist x (A n) * ‖y‖ + ‖A n‖ * dist y (B n)) atTop (𝓝 0) := by
    simpa only [dist_self, zero_mul, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := x)).dist ha).mul_const ‖y‖).add
        (ha.norm.mul ((tendsto_const_nhds (x := y)).dist hb))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn r
  apply (dist_state_mul_le p _ _ _ _).trans_lt
  simpa only [dist_flow, norm_flow] using hn

/-- KMS for the dynamics on the completed CAR algebra. -/
def IsKMS (φ : ChainAlg →L[ℂ] ℂ) : Prop :=
  ∀ x y : ChainAlg, ∃ f : ℂ → ℂ,
    KMSStrip p.β (fun t => φ (y * flow p t x)) (fun t => φ (flow p t x * y)) f

theorem state_kms (hβ : 0 < p.β) (x y : ChainAlg) :
    ∃ f : ℂ → ℂ, KMSStrip p.β (fun t => state p (y * flow p t x))
      (fun t => state p (flow p t x * y)) f := by
  obtain ⟨A, ha, hta⟩ := mem_closure_iff_seq_limit.mp (dense_local x)
  obtain ⟨B, hb, htb⟩ := mem_closure_iff_seq_limit.mp (dense_local y)
  have h (n : ℕ) : ∃ f : ℂ → ℂ, KMSStrip p.β
      (fun t => state p (B n * flow p t (A n)))
      (fun t => state p (flow p t (A n) * B n)) f := by
    obtain ⟨X, hx, ex⟩ := ha n
    obtain ⟨Y, hy, ey⟩ := hb n
    refine ⟨correlation p X Y, ?_⟩
    simp only [← ex, ← ey, flow_ofQuasi, ← ofQuasi_mul, state_ofQuasi]
    exact hx.quasi.kms p hβ hy.quasi
  choose F hF using h
  have hl := uniform_state_mul_flow p htb hta (fun _ => 0) id
  have hu := uniform_state_mul_flow p hta htb id (fun _ => 0)
  simp only [flow_zero, id_eq] at hl hu
  obtain ⟨f, hf, _⟩ := KMSStrip.limit hβ hF hl hu
  exact ⟨f, hf⟩

theorem state_isKMS (hβ : 0 < p.β) : IsKMS p (state p) := state_kms p hβ

theorem state_kms_bound (hβ : 0 < p.β) (x y : ChainAlg) :
    ∃ f : ℂ → ℂ, KMSStrip p.β (fun t => state p (y * flow p t x))
      (fun t => state p (flow p t x * y)) f ∧
      ∀ z ∈ closedStrip p.β, ‖f z‖ ≤ ‖y‖ * ‖x‖ := by
  obtain ⟨f, hf⟩ := state_kms p hβ x y
  refine ⟨f, hf, hf.norm_le hβ ?_ ?_⟩
  · intro t
    exact (norm_state_apply_le p _).trans ((norm_mul_le _ _).trans (by rw [norm_flow]))
  · intro t
    exact (norm_state_apply_le p _).trans ((norm_mul_le _ _).trans (by rw [norm_flow, mul_comm]))

end Hubbard.Line


module

public import Hubbard.LineDynamics
public import Hubbard.LineAlgebra
import Mathlib.Tactic.Linarith

/-!
# The infinite-volume Hubbard dynamics

The maps on finite boxes preserve distances for real times and send
quasi-local families to quasi-local families. Their action on the separated
completion is an isometric, strongly continuous group of star automorphisms.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (t s : ℝ)

namespace Rep

/-- Real time evolution of representatives before separation. -/
def run (x : Rep) : Rep := mk (x.quasi.act_real p t)

@[simp] theorem val_run (x : Rep) :
    (run p t x).val = act p (Complex.I * t) x.val := rfl

private theorem val_injective : Function.Injective val :=
  fun _ _ h => Subtype.ext h

theorem run_isometry : Isometry (run p t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  refine tendsto_nhds_unique (run p t x - run p t y).tendsto_norm ?_
  simpa only [val_sub, val_run, Pi.sub_apply, norm_act_real_sub] using (x-y).tendsto_norm

@[simp] theorem run_zero (x : Rep) : run p 0 x = x := by
  apply val_injective
  simp

theorem run_comp (x : Rep) : run p t (run p s x) = run p (t+s) x := by
  apply val_injective
  simp only [val_run, act_compose, Complex.ofReal_add, mul_add]

theorem run_add (x y : Rep) : run p t (x+y) = run p t x + run p t y := by
  apply val_injective
  simp only [val_run, val_add, act_add]

theorem run_mul (x y : Rep) : run p t (x*y) = run p t x * run p t y := by
  apply val_injective
  simp only [val_run, val_mul, act_mul]

theorem run_smul (z : ℂ) (x : Rep) : run p t (z • x) = z • run p t x := by
  apply val_injective
  simp only [val_run, val_smul, act_smul]

theorem run_star (x : Rep) : run p t (star x) = star (run p t x) := by
  apply val_injective
  simp [star_act]

end Rep

def transport (a : ChainAlg) : ChainAlg := Completion.map (Rep.run p t) a

theorem transport_isometry : Isometry (transport p t) :=
  (Rep.run_isometry p t).completion_map

@[fun_prop] theorem continuous_transport : Continuous (transport p t) :=
  (transport_isometry p t).continuous

theorem transport_coe (x : Rep) : transport p t x = (Rep.run p t x : ChainAlg) :=
  Completion.map_coe (Rep.run_isometry p t).uniformContinuous _

theorem transport_comp (a : ChainAlg) :
    transport p t (transport p s a) = transport p (t+s) a := by
  induction a using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => rw [transport_coe, transport_coe, transport_coe, Rep.run_comp]

theorem transport_zero (a : ChainAlg) : transport p 0 a = a := by
  induction a using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => rw [transport_coe, Rep.run_zero]

/-- Real time evolution on the infinite CAR algebra, with inverse time `-t`. -/
def flow : ChainAlg ≃⋆ₐ[ℂ] ChainAlg where
  toFun := transport p t
  invFun := transport p (-t)
  left_inv a := by rw [transport_comp, neg_add_cancel, transport_zero]
  right_inv a := by rw [transport_comp, add_neg_cancel, transport_zero]
  map_add' a b := by
    induction a, b using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      rw [← Completion.coe_add, transport_coe, Rep.run_add, Completion.coe_add,
        transport_coe, transport_coe]
  map_mul' a b := by
    induction a, b using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      rw [← Completion.coe_mul, transport_coe, Rep.run_mul, Completion.coe_mul,
        transport_coe, transport_coe]
  map_star' a := by
    induction a using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => rw [star_coe_rep, transport_coe, Rep.run_star, transport_coe, star_coe_rep]
  map_smul' z a := by
    induction a using Completion.induction_on with
    | hp =>
      apply isClosed_eq
      · exact (continuous_transport p t).comp (continuous_id.const_smul z)
      · exact (continuous_transport p t).const_smul z
    | ih x =>
      rw [← Completion.coe_smul, transport_coe, Rep.run_smul, Completion.coe_smul,
        transport_coe]

theorem flow_ofQuasi {X : Family} (hx : Quasi X) :
    flow p t (ofQuasi hx) = ofQuasi (hx.act_real p t) :=
  transport_coe p t (Rep.mk hx)

theorem flow_coe (x : Rep) : flow p t x = (Rep.run p t x : ChainAlg) :=
  transport_coe p t x

theorem flow_isometry : Isometry (flow p t) := transport_isometry p t

theorem flow_add (a : ChainAlg) : flow p (t+s) a = flow p t (flow p s a) :=
  (transport_comp p t s a).symm

@[simp] theorem flow_zero (a : ChainAlg) : flow p 0 a = a := transport_zero p a

@[simp] theorem flow_symm (a : ChainAlg) : (flow p t).symm a = flow p (-t) a := rfl

@[simp] theorem dist_flow (a b : ChainAlg) : dist (flow p t a) (flow p t b) = dist a b :=
  (flow_isometry p t).dist_eq a b

@[simp] theorem norm_flow (a : ChainAlg) : ‖flow p t a‖ = ‖a‖ := by
  simpa only [map_zero, dist_zero_right] using dist_flow p t a 0

theorem continuous_flow_ofQuasi {X : Family} (hx : Quasi X) :
    Continuous (fun t => flow p t (ofQuasi hx)) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hx.act_continuous_tail p s (show 0 < ε/2 by positivity)
  filter_upwards [hN] with t ht
  rw [flow_ofQuasi, flow_ofQuasi, dist_eq_norm, ← ofQuasi_sub]
  exact (le_of_tendsto (Quasi.tendsto_norm_ofQuasi _)
    ((eventually_ge_atTop N).mono ht)).trans_lt (by linarith)

/-- Strong continuity for every element of the separated completion. -/
theorem continuous_flow (a : ChainAlg) : Continuous (fun t => flow p t a) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨X, hx, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp (dense_local a) (ε/3) (by positivity)
  let b := ofQuasi hx.quasi
  have ht : Tendsto (fun t => flow p t b) (𝓝 s) (𝓝 (flow p s b)) :=
    (continuous_flow_ofQuasi p hx.quasi).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with t h
  refine (dist_triangle _ (flow p t b) _).trans_lt ?_
  rw [dist_flow]
  have hs := dist_triangle (flow p t b) (flow p s b) (flow p s a)
  rw [dist_flow, dist_comm b a] at hs
  change dist a b < _ at hd
  linarith

/-- Joint norm continuity in time and the observable. -/
theorem continuous_flow_joint : Continuous (fun x : ℝ × ChainAlg => flow p x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, a⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h₁ : Tendsto (fun x : ℝ × ChainAlg => flow p x.1 a) (𝓝 (s, a)) (𝓝 (flow p s a)) :=
    ((continuous_flow p a).comp continuous_fst).continuousAt
  have h₂ : Tendsto Prod.snd (𝓝 (s, a)) (𝓝 a) := continuous_snd.continuousAt
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/2) (by positivity),
    Metric.tendsto_nhds.mp h₂ (ε/2) (by positivity)] with x hx hy
  refine (dist_triangle _ (flow p x.1 a) _).trans_lt ?_
  rw [dist_flow]
  linarith

end Hubbard.Line

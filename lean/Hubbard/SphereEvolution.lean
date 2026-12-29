module

public import Hubbard.SphereClock
public import Hubbard.TraceExpansion

/-! # Evolution of observables at finitely many scales driven by common noise -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Sphere
open TraceBrownian TraceReplica TraceSystem

abbrev State (ι : Type*) := (ι → AuxSplit.Mat ℂ) × ℝ × ℝ
abbrev Field (ι : Type*) := State ι → ℝ

variable {ι : Type*}

def state (r : ι → ℝ) (t : ℝ) (ω : Ω) : State ι :=
  (fun i => flow (r i) t ω, markTime t ω, t)

def advance (r : ι → ℝ) (s t : ℝ) (w : Ω × Ω) : State ι :=
  (fun i => flow (r i) s w.1 * flow (r i) t w.2, markTime s w.1 + markTime t w.2, s+t)

def average (r : ι → ℝ) (F : Field ι) (t : ℝ) := ∫ ω, F (state r t ω) ∂prob

theorem state_zero (r : ι → ℝ) (ω : Ω) : state r 0 ω = (fun _ => 1, 0, 0) := by
  simp [state,flow,atTime,markTime,solution_zero]

theorem average_zero (r : ι → ℝ) (F : Field ι) : average r F 0 = F (fun _ => 1,0,0) := by
  simp [average,state_zero,measureReal_def]

theorem advance_law [Fintype ι] [Nonempty ι] (r : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : IdentDistrib (state r (s+t)) (advance r s t) prob joint := by
  classical
  exact (multi_law r hs ht).comp (show Measurable
    (fun p : (ι → AuxSplit.Mat ℂ) × ℝ => (p.1,p.2,s+t)) by fun_prop)

def Evolves (r : ι → ℝ) (F : Field ι) (v : State ι → Direction) (b : Field ι) : Prop :=
  Measurable F ∧ ∀ T : ℝ, 0 ≤ T →
    Increment scale (fun i : Clock T => F ∘ advance r (time i) (delta i))
      (fun i => F ∘ state r (time i)) (fun i => v ∘ state r (time i))
      (fun i => b ∘ state r (time i))

namespace Evolves
variable {r : ι → ℝ} {F G b d : Field ι} {v u : State ι → Direction}

theorem integrable (h : Evolves r F v b) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => F (state r t ω)) prob := by
  let i : Clock t := (⟨t,ht,le_rfl⟩,⟨1,zero_lt_one,le_rfl⟩)
  obtain ⟨Q,hq,_⟩ := h.2 t ht
  exact Integrable.of_comp_fst (hq.1.integrable i) (by exact NeZero.ne _)

theorem drift_integrable (h : Evolves r F v b) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => b (state r t ω)) prob := by
  let i : Clock t := (⟨t,ht,le_rfl⟩,⟨1,zero_lt_one,le_rfl⟩)
  obtain ⟨Q,hq,he⟩ := h.2 t ht
  exact (hq.2.2.1.integrable i).integral_prod_left.congr (he i)

theorem mem (h : Evolves r F v b) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (fun ω => F (state r t ω)) (↑(2*k:ℕ)) prob := by
  let i : Clock t := (⟨t,ht,le_rfl⟩,⟨1,zero_lt_one,le_rfl⟩)
  obtain ⟨Q,hq,_⟩ := h.2 t ht
  have hm := (h.integrable ht).aestronglyMeasurable
  rw [memLp_iff,← eLpNorm_comp_measurePreserving hm (measurePreserving_fst (ν := prob))]
  exact hq.1.mem i k hk

theorem const (c : ℝ) : Evolves r (fun _ => c) (fun _ => 0) (fun _ => 0) :=
  ⟨measurable_const,fun _ _ => Increment.const _⟩

theorem add (h : Evolves r F v b) (g : Evolves r G u d) :
    Evolves r (fun x => F x + G x) (fun x => v x + u x) (fun x => b x + d x) :=
  ⟨h.1.add g.1,fun T ht => (h.2 T ht).add (g.2 T ht)⟩

theorem sub (h : Evolves r F v b) (g : Evolves r G u d) :
    Evolves r (fun x => F x - G x) (fun x => v x - u x) (fun x => b x - d x) :=
  ⟨h.1.sub g.1,fun T ht => (h.2 T ht).sub (g.2 T ht)⟩

theorem const_mul (h : Evolves r F v b) (c : ℝ) :
    Evolves r (fun x => c * F x) (fun x => c • v x) (fun x => c * b x) :=
  ⟨measurable_const.mul h.1,fun T ht => (h.2 T ht).scale c⟩

theorem mul (h : Evolves r F v b) (g : Evolves r G u d) :
    Evolves r (fun x => F x * G x) (fun x => G x • v x + F x • u x)
      (fun x => b x * G x + F x * d x + inner3 (v x) (u x)) :=
  ⟨h.1.mul g.1,fun T ht => (h.2 T ht).mul (g.2 T ht)⟩

theorem sq (h : Evolves r F v b) :
    Evolves r (fun x => F x ^ 2) (fun x => (2*F x) • v x)
      (fun x => 2 * F x * b x + inner3 (v x) (v x)) :=
  ⟨h.1.pow_const _,fun T ht => (h.2 T ht).sq⟩

theorem pow (h : Evolves r F v b) (n : ℕ) :
    Evolves r (fun x => F x ^ n) (fun x => ((n:ℝ)*F x^(n-1)) • v x)
      (fun x => (n:ℝ)*F x^(n-1)*b x +
        (n:ℝ)*((n:ℝ)-1)/2*F x^(n-2)*inner3 (v x) (v x)) :=
  ⟨h.1.pow_const _,fun T ht => (h.2 T ht).pow n⟩

theorem sum {κ : Type*} (s : Finset κ) {F b : κ → Field ι} {v : κ → State ι → Direction}
    (h : ∀ k ∈ s, Evolves r (F k) (v k) (b k)) :
    Evolves r (fun x => ∑ k ∈ s, F k x) (fun x => ∑ k ∈ s, v k x)
      (fun x => ∑ k ∈ s, b k x) :=
  ⟨Finset.measurable_fun_sum _ fun k hk => (h k hk).1,fun T ht =>
    Increment.sum _ fun k hk => (h k hk).2 T ht⟩

theorem replace (h : Evolves r F v b)
    (hv : ∀ t, 0 ≤ t → ∀ᵐ ω ∂prob, v (state r t ω) = u (state r t ω))
    (hb : ∀ t, 0 ≤ t → ∀ᵐ ω ∂prob, b (state r t ω) = d (state r t ω)) :
    Evolves r F u d :=
  ⟨h.1,fun T ht => (h.2 T ht).replace (fun i => hv _ (time_nonneg i)) (fun i => hb _ (time_nonneg i))⟩

theorem clock : Evolves r (fun x => x.2.2) (fun _ => 0) (fun _ => 1) := by
  refine ⟨by fun_prop,fun T ht => ⟨fun _ _ => 1,?_,fun _ => ae_of_all _ fun _ => by simp⟩⟩
  have hm : AllMoments joint (fun i : Clock T => fun _ => time i) :=
    AllMoments.bounded fun i => (Real.norm_of_nonneg (time_nonneg i)).le.trans (time_le i)
  simp only [Function.comp_apply,state,linear,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  refine ⟨hm,Quadratic.zero,AllMoments.const _,_,Quadratic.zero,fun i => ae_of_all _ fun _ => ?_⟩
  simp [advance,scale,delta]

def axis3 : Direction := ![0,0,1]

theorem mark : Evolves r (fun x => x.2.1) (fun _ => axis3) (fun _ => 0) := by
  refine ⟨by fun_prop,fun T ht => ⟨fun _ _ => 0,?_,fun _ => ae_of_all _ fun _ => by simp⟩⟩
  have hm : AllMoments prob (fun _ : Clock T => m) :=
    AllMoments.fixed fun _ _ => memLp_m (by finiteness)
  have hs : AllMoments prob (fun i : Clock T => fun _ => Real.sqrt (time i)) :=
    AllMoments.bounded fun i => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le.trans
      (Real.sqrt_le_sqrt (time_le i))
  have he (w : Ω) : linear axis3 w = m w := by simp [linear,axis3,Fin.sum_univ_three,m]
  simp only [Function.comp_apply,state,he]
  refine ⟨(hs.mul hm).fst,hm.snd,Quadratic.zero,_,Quadratic.zero,fun i => ae_of_all _ fun _ => ?_⟩
  simp [advance,markTime,delta,scale,Real.sqrt_sq i.2.property.1.le]

variable [Fintype ι] [Nonempty ι]

theorem drift (h : Evolves r F v b) : Drift (average r F) (average r b) := by
  refine drift_of_increment (F := fun s t => F ∘ advance r s t)
    (x := fun s => F ∘ state r s) (d := fun s => b ∘ state r s)
    (v := fun s => v ∘ state r s) h.2 ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  exact fun _ _ hs ht => ((advance_law r hs ht).comp h.1).integral_eq.symm

theorem continuous (h : Evolves r F v b) : ContinuousOn (average r F) (Set.Ici 0) :=
  h.drift.continuous

theorem derivative (h : Evolves r F v b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (he : ∀ t, 0 ≤ t → average r b t = g t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (average r F) (g t) (Set.Ici 0) t := by
  rw [← he t ht]
  exact h.drift.derivative (hg.congr fun s hs => he s hs) ht

end Evolves
end Hubbard.Sphere

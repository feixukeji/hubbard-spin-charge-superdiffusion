module

public import Hubbard.LineOrbitPair
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.Ring

/-!
# Momentum inner products from actual analytic densities

The generating set consists of all complex-time orbits of local CAR
observables. The form is defined by a convergent series on their span.
The finite Fourier averages prove its positivity. The separated completion
then identifies all zero-norm densities, including the constants.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped ComplexOrder

namespace Hubbard.Line

variable (p : Model) (k : ℝ) {X Y : Family} {a b c : ChainAlg}

/-- Analytic densities in the quasi-local CAR algebra. -/
def orbitSet : Set ChainAlg := {a | ∃ X : Family, ∃ hx : Local X, ∃ z : ℂ, a = localOrbit p hx z}

def lineSpan : Submodule ℂ ChainAlg := Submodule.span ℂ (orbitSet p)

theorem orbit_mem_span (hx : Local X) (z : ℂ) : localOrbit p hx z ∈ lineSpan p :=
  Submodule.subset_span ⟨X, hx, z, rfl⟩

theorem local_mem_span (hx : Local X) : ofQuasi hx.quasi ∈ lineSpan p := by
  simpa only [localOrbit_zero] using orbit_mem_span p hx 0

theorem flow_mem_span (t : ℝ) (ha : a ∈ lineSpan p) : flow p t a ∈ lineSpan p := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨X, hx, z, rfl⟩ := hu
    rw [flow_localOrbit]
    exact orbit_mem_span p hx _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

/-- The unweighted correlation in the displacement variable. -/
def pairAt (a b : ChainAlg) (x : ℤ) := chainCov p (star a) (translate x b)

theorem pairAt_add_left (a b c : ChainAlg) (x : ℤ) :
    pairAt p (a+b) c x = pairAt p a c x + pairAt p b c x := by
  simp only [pairAt, chainCov, star_add, add_mul, map_add]
  ring

theorem pairAt_add_right (a b c : ChainAlg) (x : ℤ) :
    pairAt p a (b+c) x = pairAt p a b x + pairAt p a c x := by
  simp only [pairAt, chainCov, map_add, mul_add]
  ring

theorem pairAt_smul_left (r : ℂ) (a b : ChainAlg) (x : ℤ) :
    pairAt p (r • a) b x = star r * pairAt p a b x := by
  simp only [pairAt, chainCov, star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

theorem pairAt_smul_right (r : ℂ) (a b : ChainAlg) (x : ℤ) :
    pairAt p a (r • b) x = r * pairAt p a b x := by
  simp only [pairAt, chainCov, map_smul, mul_smul_comm, smul_eq_mul]
  ring

theorem pairAt_star (a b : ChainAlg) (x : ℤ) :
    star (pairAt p b a x) = pairAt p a b (-x) := by
  have he := chainCov_translate_pair p (star a) b x 0
  rw [translate_zero, zero_sub] at he
  change chainCov p (translate x (star a)) b = _ at he
  rw [pairAt, pairAt, ← he, chainCov, chainCov, star_sub, star_mul,
    ← state_star p (star b * translate x a), star_mul, star_star, map_star (translate x)]
  simp only [state_star, star_star]

theorem pairAt_flow (t : ℝ) (a b : ChainAlg) (x : ℤ) :
    pairAt p (flow p t a) (flow p t b) x = pairAt p a b x := by
  rw [pairAt, ← map_star, translate_flow, chainCov_flow, pairAt]

theorem summable_pairAt (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    Summable (pairAt p a b) := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨X, hx, z, rfl⟩ := hu
    induction hb using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨Y, hy, w, rfl⟩ := hv
      exact (hx.adjoint.summable_chainCov_orbit p hy (w - star z)).congr fun x =>
        (chainCov_star_orbit p hx hy x z w).symm
    | zero => unfold pairAt; simp [chainCov]
    | add _ _ _ _ h₁ h₂ => exact (h₁.add h₂).congr fun x => (pairAt_add_right p _ _ _ x).symm
    | smul r _ _ h => exact (h.mul_left r).congr fun x => (pairAt_smul_right p r _ _ x).symm
  | zero => unfold pairAt; simp [chainCov]
  | add _ _ _ _ h₁ h₂ => exact (h₁.add h₂).congr fun x => (pairAt_add_left p _ _ _ x).symm
  | smul r _ _ h => exact (h.mul_left (star r)).congr fun x => (pairAt_smul_left p r _ _ x).symm

/-- The physical momentum product, before quotient and completion. -/
def momentumPair (a b : ChainAlg) : ℂ := ∑' x : ℤ, phase k x * pairAt p a b x

theorem momentumPair_limit (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    Tendsto (fun n => chainCov p (star (momentumSum k n a)) (momentumSum k n b) / (n : ℂ))
      atTop (𝓝 (momentumPair p k a b)) :=
  chainCov_phase_mean_limit p k (summable_pairAt p ha hb)

theorem momentumPair_nonneg (ha : a ∈ lineSpan p) : 0 ≤ momentumPair p k a a :=
  chainCov_phase_sum_nonneg p k (summable_pairAt p ha ha)

theorem momentumPair_star (a b : ChainAlg) :
    star (momentumPair p k b a) = momentumPair p k a b := by
  rw [momentumPair, tsum_star, momentumPair, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro x
  change star (phase k (-x) * pairAt p b a (-x)) = phase k x * pairAt p a b x
  rw [star_mul, pairAt_star, phase_neg, star_star, neg_neg, mul_comm]

theorem momentumPair_add_left (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p)
    (hc : c ∈ lineSpan p) :
    momentumPair p k (a+b) c = momentumPair p k a c + momentumPair p k b c := by
  simp only [momentumPair, pairAt_add_left, mul_add]
  exact (summable_phase_mul k (summable_pairAt p ha hc)).tsum_add
    (summable_phase_mul k (summable_pairAt p hb hc))

theorem momentumPair_smul_left (r : ℂ) (a b : ChainAlg) :
    momentumPair p k (r • a) b = star r * momentumPair p k a b := by
  rw [momentumPair, momentumPair, ← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [pairAt_smul_left, mul_left_comm]

theorem momentumPair_flow (t : ℝ) (a b : ChainAlg) :
    momentumPair p k (flow p t a) (flow p t b) = momentumPair p k a b := by
  simp only [momentumPair, pairAt_flow]

/-- Use a fresh type so that the form does not inherit the operator norm. -/
def Modes (_k : ℝ) := ↥(lineSpan p)

namespace Modes

instance : AddCommGroup (Modes p k) := inferInstanceAs (AddCommGroup ↥(lineSpan p))
instance : Module ℂ (Modes p k) := inferInstanceAs (Module ℂ ↥(lineSpan p))

def mk (ha : a ∈ lineSpan p) : Modes p k := (⟨a, ha⟩ : ↥(lineSpan p))
variable {p k}
def val (u : Modes p k) : ChainAlg := (show ↥(lineSpan p) from u).val
theorem mem (u : Modes p k) : u.val ∈ lineSpan p := (show ↥(lineSpan p) from u).property

@[simp] theorem val_mk (ha : a ∈ lineSpan p) : (mk p k ha).val = a := rfl
@[simp] theorem val_add (u v : Modes p k) : (u+v).val = u.val + v.val := rfl
@[simp] theorem val_smul (r : ℂ) (u : Modes p k) : (r • u).val = r • u.val := rfl

@[ext] theorem ext {u v : Modes p k} (h : u.val = v.val) : u = v :=
  Subtype.ext h

variable (p k)

@[instance_reducible] def core : PreInnerProductSpace.Core ℂ (Modes p k) where
  inner u v := momentumPair p k u.val v.val
  conj_inner_symm u v := momentumPair_star p k u.val v.val
  re_inner_nonneg u := (Complex.nonneg_iff.mp (momentumPair_nonneg p k u.mem)).1
  add_left u v w := momentumPair_add_left p k u.mem v.mem w.mem
  smul_left u v r := momentumPair_smul_left p k r u.val v.val

instance : SeminormedAddCommGroup (Modes p k) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core p k)

instance : InnerProductSpace ℂ (Modes p k) := InnerProductSpace.ofCore (core p k)

end Modes

/-- Completion in the Gibbs covariance seminorm at momentum k. -/
abbrev MomentumSpace := Completion (Modes p k)

/-- Space of translation sums per unit length. -/
abbrev LineHilbert := MomentumSpace p 0

def vector (ha : a ∈ lineSpan p) : MomentumSpace p k := (Modes.mk p k ha : Modes p k)

theorem inner_vector (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    inner ℂ (vector p k ha) (vector p k hb) = momentumPair p k a b := by
  rw [vector, vector, Completion.inner_coe]
  rfl

end Hubbard.Line

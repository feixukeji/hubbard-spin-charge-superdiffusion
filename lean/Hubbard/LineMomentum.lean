module

public import Hubbard.LineModes
public import Hubbard.LineMomentumBound
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Finite-support bounds and the action of time translations

Local densities give actual vectors in the completion, including at zero
momentum. Real-time evolution preserves the covariance form and descends
to a unitary group. No inverse bound from a covariance norm to the operator
norm is required.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
namespace Hubbard.Line

variable (p : Model) (k : ℝ) {a b : ChainAlg} {l r : ℤ} {X Y : Family}

instance momentumReal : InnerProductSpace ℝ (MomentumSpace p k) :=
  InnerProductSpace.rclikeToReal ℂ _

theorem vector_add (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    vector p k ((lineSpan p).add_mem ha hb) = vector p k ha + vector p k hb :=
  Completion.coe_add (Modes.mk p k ha) (Modes.mk p k hb)

theorem vector_smul (ha : a ∈ lineSpan p) (c : ℂ) :
    vector p k ((lineSpan p).smul_mem c ha) = c • vector p k ha :=
  Completion.coe_smul c (Modes.mk p k ha)

theorem vector_zero : vector p k (Submodule.zero_mem (lineSpan p)) = 0 :=
  Completion.coe_zero

theorem vector_congr (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) (h : a = b) :
    vector p k ha = vector p k hb := by subst b; rfl

theorem inner_vector_real (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    inner ℝ (vector p k ha) (vector p k hb) = (momentumPair p k a b).re := by
  rw [real_inner_eq_re_inner ℂ, inner_vector]
  rfl

theorem norm_sq_vector (ha : a ∈ lineSpan p) :
    ‖vector p k ha‖ ^ 2 = (momentumPair p k a a).re := by
  rw [← real_inner_self_eq_norm_sq, inner_vector_real]

theorem alg_mem_span {S : Set ℤ} (ha : a ∈ CARTrace.alg annihilate S) : a ∈ lineSpan p := by
  obtain ⟨X, hx, rfl, _⟩ := exists_supported_local ha
  exact local_mem_span p hx

/-- Densities supported on an interval of diameter d cost at most
a constant times sqrt(d+1) in the completed space. -/
theorem norm_vector_stateNorm_le (ha : a ∈ CARTrace.alg annihilate (Set.Icc l r)) :
    ‖vector p k (alg_mem_span p ha)‖ ≤
      Real.sqrt (momentumBound p * ((r-l).natAbs + 1 : ℝ)) * stateNorm p a := by
  have h := (Complex.re_le_norm _).trans (norm_tsum_phase_chainCov_stateNorm_le p k ha)
  have h' : ‖vector p k (alg_mem_span p ha)‖ ^ 2 ≤ _ := (norm_sq_vector p k _).le.trans h
  have hm := momentumBound_pos p
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (show
    0 ≤ momentumBound p * ((r-l).natAbs + 1 : ℝ) by positivity),
    Real.sqrt_sq (stateNorm_nonneg p a)] using Real.sqrt_le_sqrt h'

theorem norm_vector_le (ha : a ∈ CARTrace.alg annihilate (Set.Icc l r)) :
    ‖vector p k (alg_mem_span p ha)‖ ≤
      Real.sqrt (momentumBound p * ((r-l).natAbs + 1 : ℝ)) * ‖a‖ :=
  (norm_vector_stateNorm_le p k ha).trans (mul_le_mul_of_nonneg_left
    (stateNorm_le p a) (Real.sqrt_nonneg _))

theorem one_mem_span : (1 : ChainAlg) ∈ lineSpan p := by
  simpa only [ofQuasi_one] using local_mem_span p Local.one

theorem vector_one : vector p k (one_mem_span p) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_vector]
  simp [momentumPair, pairAt, chainCov, state_one]

/-- A local density at any complex time, in the momentum completion. -/
def modeOrbit (hx : Local X) (z : ℂ) : MomentumSpace p k := vector p k (orbit_mem_span p hx z)

theorem modeOrbit_zero (hx : Local X) : modeOrbit p k hx 0 = vector p k (local_mem_span p hx) :=
  vector_congr p k _ _ (localOrbit_zero p hx)

theorem inner_modeOrbit (hx : Local X) (hy : Local Y) (z w : ℂ) :
    inner ℂ (modeOrbit p k hx z) (modeOrbit p k hy w) =
    ∑' x : ℤ, phase k x * chainCov p (ofQuasi hx.adjoint.quasi)
      (translate x (localOrbit p hy (w - star z))) := by
  simp only [modeOrbit, inner_vector, momentumPair, pairAt, chainCov_star_orbit]

theorem inner_modeOrbit_zero (hx : Local X) (hy : Local Y) (z w : ℂ) :
    inner ℂ (modeOrbit p 0 hx z) (modeOrbit p 0 hy w) =
      sumOrbit p hx.adjoint hy (w - star z) := by
  simp only [inner_modeOrbit, phase_zero_left, one_mul, sumOrbit]

theorem ext_modeOrbit {u v : MomentumSpace p k}
    (h : ∀ {X : Family} (hx : Local X) (z : ℂ),
      inner ℂ (modeOrbit p k hx z) u = inner ℂ (modeOrbit p k hx z) v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  induction w using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := u)))
      (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := v)))
  | ih w =>
    suffices hs : ∀ {a : ChainAlg} (ha : a ∈ lineSpan p),
        inner ℂ (vector p k ha) u = inner ℂ (vector p k ha) v from hs w.mem
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨X, hx, z, rfl⟩ := ha
      exact h hx z
    | zero => rw [vector_zero, inner_zero_left, inner_zero_left]
    | add a b ha hb h₁ h₂ =>
      rw [vector_add p k ha hb, inner_add_left, inner_add_left, h₁, h₂]
    | smul c a ha h₁ =>
      rw [vector_smul p k ha c, inner_smul_left, inner_smul_left, h₁]

/-- The isometry on analytic representatives, with values in the completion. -/
def modeStep (t : ℝ) : Modes p k →ₗᵢ[ℂ] MomentumSpace p k where
  toFun u := vector p k (flow_mem_span p t u.mem)
  map_add' u v := by
    rw [← vector_add]
    apply vector_congr
    exact map_add (flow p t) _ _
  map_smul' r u := by
    rw [RingHom.id_apply, ← vector_smul]
    apply vector_congr
    exact map_smul (flow p t) r _
  norm_map' u := by
    have h : ‖vector p k (flow_mem_span p t u.mem)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_vector, momentumPair_flow, ← inner_self_eq_norm_sq (𝕜 := ℂ) u]
      rfl
    change ‖vector p k (flow_mem_span p t u.mem)‖ = ‖u‖
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

def modeFlow (t : ℝ) : MomentumSpace p k →ₗᵢ[ℂ] MomentumSpace p k :=
  (modeStep p k t).fromCompletion

@[simp] theorem modeFlow_vector (t : ℝ) (ha : a ∈ lineSpan p) :
    modeFlow p k t (vector p k ha) = vector p k (flow_mem_span p t ha) :=
  (modeStep p k t).fromCompletion_apply_coe (Modes.mk p k ha)

theorem modeFlow_modeOrbit (t : ℝ) (hx : Local X) (z : ℂ) :
    modeFlow p k t (modeOrbit p k hx z) = modeOrbit p k hx (t + z) := by
  rw [modeOrbit, modeFlow_vector]
  exact vector_congr p k _ _ (flow_localOrbit p hx t z)

@[simp] theorem modeFlow_zero (u : MomentumSpace p k) : modeFlow p k 0 u = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (modeFlow p k 0).continuous continuous_id
  | ih u =>
    change modeFlow p k 0 (vector p k u.mem) = vector p k u.mem
    rw [modeFlow_vector]
    exact vector_congr p k _ _ (flow_zero p _)

theorem modeFlow_add (s t : ℝ) (u : MomentumSpace p k) :
    modeFlow p k (s+t) u = modeFlow p k s (modeFlow p k t u) := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq (modeFlow p k (s+t)).continuous
      ((modeFlow p k s).continuous.comp (modeFlow p k t).continuous)
  | ih u =>
    change modeFlow p k (s+t) (vector p k u.mem) = modeFlow p k s (modeFlow p k t (vector p k u.mem))
    rw [modeFlow_vector, modeFlow_vector, modeFlow_vector]
    exact vector_congr p k _ _ (flow_add p s t _)

def modeUnitary (t : ℝ) : MomentumSpace p k ≃ₗᵢ[ℂ] MomentumSpace p k :=
  LinearIsometryEquiv.ofSurjective (modeFlow p k t) fun u =>
    ⟨modeFlow p k (-t) u, by rw [← modeFlow_add, add_neg_cancel, modeFlow_zero]⟩

def modeFlowReal (t : ℝ) : MomentumSpace p k →ₗᵢ[ℝ] MomentumSpace p k where
  toLinearMap := (modeFlow p k t).toLinearMap.restrictScalars ℝ
  norm_map' := (modeFlow p k t).norm_map

end Hubbard.Line

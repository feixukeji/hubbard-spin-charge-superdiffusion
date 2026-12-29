module

public import Hubbard.LineTruncations
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The centred GNS space for the infinite-volume Gibbs state

Completing the covariance seminorm on the quasi-local CAR algebra kills
the constants. Spatial and time translations act by commuting isometries.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped ComplexOrder
namespace Hubbard.Line.GNS

variable (p : Model)

def Pre (_p : Model) := ChainAlg

namespace Pre

instance : AddCommGroup (Pre p) := inferInstanceAs (AddCommGroup ChainAlg)
instance : Module ℂ (Pre p) := inferInstanceAs (Module ℂ ChainAlg)

def mk (A : ChainAlg) : Pre p := A
def val {p : Model} (u : Pre p) : ChainAlg := u

@[instance_reducible] def core : PreInnerProductSpace.Core ℂ (Pre p) where
  inner u v := chainCov p (star u.val) v.val
  conj_inner_symm u v := by
    have h := pairAt_star p u.val v.val 0
    rw [pairAt, pairAt, neg_zero, translate_zero] at h
    exact h
  re_inner_nonneg u := (Complex.nonneg_iff.mp (chainCov_square_nonneg p u.val)).1
  add_left u v w := by
    have h := pairAt_add_left p u.val v.val w.val 0
    simp only [pairAt, translate_zero] at h
    exact h
  smul_left u v r := by
    have h := pairAt_smul_left p r u.val v.val 0
    simp only [pairAt, translate_zero] at h
    exact h

instance : SeminormedAddCommGroup (Pre p) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core p)

instance : InnerProductSpace ℂ (Pre p) := InnerProductSpace.ofCore (core p)

end Pre

abbrev Space := Completion (Pre p)

def ket : ChainAlg →ₗ[ℂ] Space p where
  toFun A := (Pre.mk p A : Pre p)
  map_add' A B := Completion.coe_add (Pre.mk p A) (Pre.mk p B)
  map_smul' r A := Completion.coe_smul r (Pre.mk p A)

theorem inner_ket (A B : ChainAlg) :
    inner ℂ (ket p A) (ket p B) = chainCov p (star A) B := by
  change inner ℂ (↑(Pre.mk p A) : Space p) (↑(Pre.mk p B) : Space p) = _
  rw [Completion.inner_coe]
  rfl

@[simp] theorem ket_one : ket p 1 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_ket]
  simp [chainCov]

@[simp] theorem ket_centred (A : ChainAlg) : ket p (LR.centred p A) = ket p A := by
  simp [LR.centred]

theorem norm_sq_ket (A : ChainAlg) : ‖ket p A‖ ^ 2 = (chainCov p (star A) A).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ket]
  rfl

theorem norm_ket_centred (A : ChainAlg) : ‖ket p A‖ = stateNorm p (LR.centred p A) := by
  have h := norm_sq_ket p (LR.centred p A)
  rw [ket_centred, chainCov, LR.state_centred, mul_zero, sub_zero] at h
  rw [stateNorm, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_ket_le_stateNorm (A : ChainAlg) : ‖ket p A‖ ≤ stateNorm p A := by
  apply le_of_sq_le_sq _ (stateNorm_nonneg p A)
  rw [norm_sq_ket, chainCov, stateNorm_sq, Complex.sub_re, state_star]
  exact sub_le_self _ (Complex.nonneg_iff.mp (star_mul_self_nonneg (state p A))).1

theorem norm_ket_le (A : ChainAlg) : ‖ket p A‖ ≤ ‖A‖ :=
  (norm_ket_le_stateNorm p A).trans (stateNorm_le p A)

def ketL : ChainAlg →L[ℂ] Space p := (ket p).mkContinuous 1 fun A => by
  rw [one_mul]
  exact norm_ket_le p A

theorem continuous_ket : Continuous (ket p) := (ketL p).continuous

theorem induction_ket {C : Space p → Prop} (v : Space p)
    (hc : IsClosed {u | C u}) (h : ∀ A, C (ket p A)) : C v := by
  induction v using Completion.induction_on with
  | hp => exact hc
  | ih v => exact h v.val

def step (f : ChainAlg ≃⋆ₐ[ℂ] ChainAlg)
    (hf : ∀ A : ChainAlg, chainCov p (star (f A)) (f A) = chainCov p (star A) A) :
    Pre p →ₗᵢ[ℂ] Space p where
  toFun u := ket p (f u.val)
  map_add' u v := by
    change ket p (f (u.val + v.val)) = _
    rw [map_add, map_add]
  map_smul' r u := by
    change ket p (f (r • u.val)) = _
    rw [map_smul, map_smul, RingHom.id_apply]
  norm_map' u := by
    have h : ‖ket p (f u.val)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_ket, hf, ← inner_self_eq_norm_sq (𝕜 := ℂ) u]
      rfl
    change ‖ket p (f u.val)‖ = ‖u‖
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem cov_shift (n : ℤ) (A : ChainAlg) :
    chainCov p (star (translate n A)) (translate n A) = chainCov p (star A) A := by
  rw [← map_star, chainCov_translate_pair, sub_self, translate_zero]
  rfl

theorem cov_run (t : ℝ) (A : ChainAlg) :
    chainCov p (star (flow p t A)) (flow p t A) = chainCov p (star A) A := by
  rw [← map_star, chainCov_flow]

def shift (n : ℤ) : Space p →ₗᵢ[ℂ] Space p :=
  (step p (translate n) (cov_shift p n)).fromCompletion

def run (t : ℝ) : Space p →ₗᵢ[ℂ] Space p :=
  (step p (flow p t) (cov_run p t)).fromCompletion

@[simp] theorem shift_ket (n : ℤ) (A : ChainAlg) :
    shift p n (ket p A) = ket p (translate n A) :=
  (step p (translate n) (cov_shift p n)).fromCompletion_apply_coe (Pre.mk p A)

@[simp] theorem run_ket (t : ℝ) (A : ChainAlg) :
    run p t (ket p A) = ket p (flow p t A) :=
  (step p (flow p t) (cov_run p t)).fromCompletion_apply_coe (Pre.mk p A)

@[simp] theorem shift_zero (u : Space p) : shift p 0 u = u := by
  refine induction_ket p (C := fun v => shift p 0 v = v) u (isClosed_eq (shift p 0).continuous continuous_id) fun A => ?_
  rw [shift_ket, translate_zero]
  rfl

theorem shift_add (m n : ℤ) (u : Space p) :
    shift p (m+n) u = shift p m (shift p n u) := by
  refine induction_ket p u (isClosed_eq (shift p (m+n)).continuous
    ((shift p m).continuous.comp (shift p n).continuous)) fun A => ?_
  rw [Function.comp_apply, shift_ket, shift_ket, shift_ket, add_comm, translate_add_apply]

@[simp] theorem run_zero (u : Space p) : run p 0 u = u := by
  refine induction_ket p (C := fun v => run p 0 v = v) u (isClosed_eq (run p 0).continuous continuous_id) fun A => ?_
  rw [run_ket, flow_zero]

theorem run_add (s t : ℝ) (u : Space p) :
    run p (s+t) u = run p s (run p t u) := by
  refine induction_ket p u (isClosed_eq (run p (s+t)).continuous
    ((run p s).continuous.comp (run p t).continuous)) fun A => ?_
  rw [Function.comp_apply, run_ket, run_ket, run_ket, flow_add]

theorem shift_run (m : ℤ) (t : ℝ) (u : Space p) :
    shift p m (run p t u) = run p t (shift p m u) := by
  refine induction_ket p u (isClosed_eq ((shift p m).continuous.comp (run p t).continuous)
    ((run p t).continuous.comp (shift p m).continuous)) fun A => ?_
  rw [Function.comp_apply, Function.comp_apply, run_ket, shift_ket, shift_ket, run_ket, translate_flow]

theorem inner_shift (m : ℤ) (u v : Space p) :
    inner ℂ (shift p m u) v = inner ℂ u (shift p (-m) v) := by
  rw [← (shift p m).inner_map_map u, ← shift_add, add_neg_cancel, shift_zero]

theorem inner_run (t : ℝ) (u v : Space p) :
    inner ℂ (run p t u) v = inner ℂ u (run p (-t) v) := by
  rw [← (run p t).inner_map_map u, ← run_add, add_neg_cancel, run_zero]

theorem induction_local {C : Space p → Prop} (v : Space p) (hc : IsClosed {u | C u})
    (h : ∀ (l r : ℤ) (A : ChainAlg), A ∈ CARTrace.alg annihilate (Set.Icc l r) →
      C (ket p A)) : C v := by
  refine induction_ket p v hc fun A =>
    closure_minimal ?_ (hc.preimage (continuous_ket p)) (dense_local A)
  rintro B ⟨X, hx, rfl⟩
  obtain ⟨r, hr⟩ := hx
  exact h (-r) r _ (CARTrace.alg_mono (fun i hi => by
    rw [Finset.mem_coe, mem_box] at hi
    rw [Set.mem_Icc]
    omega) hr.mem_alg)

end Hubbard.Line.GNS

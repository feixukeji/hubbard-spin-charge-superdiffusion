module

public import Hubbard.CubicPhysical
public import Hubbard.CubicDerivativeCost
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The norm of the recovered pair error on the infinite chain

Differentiating all rows at a common displacement gives a finite sum in
the zero-momentum Hilbert space. The many-point bound on this derivative
uses the grid bound of the distinguished partial derivative. The signed
sum of the pair covariance controls the constant part.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {p : Model} {C c R M d D z σ ℓ : ℝ} {m g n : ℕ} {f : Profile m}
  {θ : ℝ → ℝ}

theorem deriv_physicalSlice (p : Model) (hf : ContDiff ℝ ∞ f)
    (s : Finset (OldSites m)) (b : Axis) (a : Fin m → Axis) (z : ℝ) :
    HasDerivAt (physicalSlice p s f b a)
      (physicalSlice p s (partialAt none f) b a z) z := by
  apply HasDerivAt.fun_sum (A := fun y t => slice f y t • currentWord p b a 0 y)
  intro y _
  have hy : HasDerivAt (row y) (Pi.single none 1) z := by
    rw [hasDerivAt_pi]
    intro i
    cases i with
    | none =>
      rw [Pi.single_eq_same]
      exact hasDerivAt_id' z
    | some i =>
      rw [Pi.single_eq_of_ne (by simp)]
      exact hasDerivAt_const z (y i:ℝ)
  have hr := (hf.differentiable (by simp) (row y z)).hasFDerivAt.comp_hasDerivAt z hy
  have hc : HasDerivAt (slice f y) (slice (partialAt none f) y z) z :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hr
  exact hc.smul_const _

theorem PhysicalScale.slice_difference (hr : PhysicalScale p C c R)
    (hm : (m:ℝ)+1 ≤ C*Real.log R) (hg : g ≤ m)
    (hf : ContDiff ℝ ∞ f) (hf' : GridBound none (partialAt none f) M)
    (hs : SpanBound D f) (hd : Separated g d f)
    (hb : D + |z| ≤ C*R) (hgap : c*R^(1/4:ℝ) ≤ d - |z|)
    (s : Finset (OldSites m)) (b : Axis) (a : Fin m → Axis) :
    ‖physicalSlice p s f b a z - physicalSlice p s f b a 0‖ ≤ physicalCost p * M * |z| := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (-|z|) |z|) :
      ‖physicalSlice p s (partialAt none f) b a t‖ ≤ physicalCost p * M := by
    have ht' : |t| ≤ |z| := abs_le.mpr ht
    exact hr.slice_bound hm hg hf' (hs.partialAt _) (hd.partialAt _)
      (by linarith) (by linarith) s b a
  simpa only [sub_zero,Real.norm_eq_abs] using
    (convex_Icc (𝕜 := ℝ) (-|z|) |z|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (deriv_physicalSlice p hf s b a t).hasDerivWithinAt) h
      (show (0:ℝ) ∈ Set.Icc (-|z|) |z| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
      (abs_le.mp (le_refl |z|))

theorem pairError_eq (p : Model) (θ : ℝ → ℝ) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :
    let s := box m (D+(2*ℓ+2))
    pairError p θ D ℓ f b a = recovery p θ ℓ (physicalSlice p s f b a) 0 -
      physicalSlice p s f b a 0 := by
  simp only [pairError,physicalSlice,recovery,sub_smul,Finset.sum_sub_distrib]
  congr 1
  simp only [smul_eq_mul,mul_smul,Finset.sum_smul,← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

theorem shiftArg_bound (r : ℤ) : |shiftArg r| ≤ (1+(r.natAbs:ℝ))/3 := by
  rw [shiftArg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h := abs_add_le (1:ℝ) (r:ℝ)
  rw [abs_one,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  linarith

theorem shiftArg_window (hℓ : 0 ≤ ℓ) {r : ℤ} (hr : r ∈ offsets ℓ) :
    |shiftArg r| ≤ 2*ℓ+2 := by
  have hb : -(⌈2*ℓ⌉:ℝ) ≤ r ∧ (r:ℝ) ≤ ⌈2*ℓ⌉ := by
    exact_mod_cast Finset.mem_Icc.mp hr
  rw [shiftArg,abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one (2*ℓ)]

def pairCost (p : Model) (σ : ℝ) (n : ℕ) :=
  physicalCost p * (‖scale p‖ * firstMoment p / (3*σ) + tailCost p * bandRate p ^ n)

theorem PhysicalScale.pairError_bound (hr : PhysicalScale p C c R)
    (hm : (m:ℝ)+1 ≤ C*Real.log R) (hg : g ≤ m)
    (hf : CoeffBound none σ f M) (hs : SpanBound D f) (hd : Separated g d f)
    (hθ : Cutoff θ) (hn : (n:ℝ)+1 ≤ ℓ)
    (hb : D + (2*ℓ+2) ≤ C*R) (hgap : c*R^(1/4:ℝ) ≤ d - (2*ℓ+2))
    (b : Axis) (a : Fin m → Axis) :
    ‖pairError p θ D ℓ f b a‖ ≤ pairCost p σ n * M := by
  obtain ⟨A,hA,hD⟩ := hf.first
  have h₁ : A none ≤ M/σ := (Finset.single_le_sum (f := A)
    (fun i _ => (hA i).nonneg) (Finset.mem_univ none)).trans hD
  have hM := (hA none).nonneg.trans h₁
  have hc := physicalCost_pos p
  have hℓ : 0 ≤ ℓ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let s := box m (D+(2*ℓ+2))
  let F := physicalSlice p s f b a
  have h₀ : ‖F 0‖ ≤ physicalCost p * M :=
    hr.slice_bound hm hg hf.grid hs hd (by rw [abs_zero]; linarith)
      (by rw [abs_zero]; linarith) s b a
  have h (r : ℤ) (hr' : r ∈ offsets ℓ) :
      ‖F (0+shiftArg r) - F 0‖ ≤ physicalCost p * (M/σ) / 3 * (1+(r.natAbs:ℝ)) := by
    rw [zero_add]
    have hw := shiftArg_window hℓ hr'
    refine (hr.slice_difference (z := shiftArg r) hm hg hf.smooth ((hA none).mono h₁) hs hd
      (by linarith) (by linarith) s b a).trans ?_
    exact (mul_le_mul_of_nonneg_left (shiftArg_bound r) (by positivity :
      0 ≤ physicalCost p * (M/σ))).trans_eq (by ring)
  rw [pairError_eq]
  refine (recovery_error p hθ hn F 0 (by positivity) h).trans ?_
  have ht := tailCost_nonneg p
  have hq := bandRate_pos p
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ tailCost p * bandRate p ^ n))).trans_eq ?_
  unfold pairCost
  ring

end Hubbard.Line.Cubic

module

public import Hubbard.CubicRotation

/-!
# First replacement of the physical current in the zero-momentum space

The finite representative uses a single translate of each barycentre.
The coefficient at the original current is one, up to an explicitly
controlled multiple of the current. The other terms are kept separate.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

variable {p : Model} {s : Finset ℤ} {G : Kernel}
  {θ : ℝ → ℝ} {ℓ : ℝ} {f : ℝ → ℂ}

theorem axisRecovered_mem (p : Model) (s : Finset ℤ) (G : Kernel) (a : Axis) :
    axisRecovered p s G a ∈ lineSpan p :=
  (lineSpan p).smul_mem _ ((lineSpan p).sum_mem
    (fun x _ => (lineSpan p).smul_mem _ (currentAxis_mem p a x)))

theorem vector_currentAxis (p : Model) (a : Axis) (x : ℤ) :
    vector p 0 (currentAxis_mem p a x) = vector p 0 (currentAxis_mem p a 0) := by
  rw [← vector_translate_zero p (currentAxis_mem p a 0) x]
  exact vector_congr _ _ _ _ (by rw [translate_currentAxis,zero_add])

theorem axisRecovered_vector (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) (a : Axis) :
    vector p 0 (axisRecovered_mem p s (kernel θ ℓ f) a) =
      coefficient p θ ℓ • vector p 0 (currentAxis_mem p a 0) := by
  let G := kernel θ ℓ f
  let g := densityPair p .spin
  let h := fun x => (lineSpan p).smul_mem (pair s G g x) (currentAxis_mem p a x)
  refine (vector_smul p 0 ((lineSpan p).sum_mem (t := s) (fun x _ => h x))
    (scale p)).trans ?_
  rw [vector_sum p 0 s h]
  have hv (x : ℤ) : vector p 0 (h x) = pair s G g x • vector p 0 (currentAxis_mem p a 0) := by
    refine (vector_smul p 0 (currentAxis_mem p a x) (pair s G g x)).trans ?_
    rw [vector_currentAxis]
  simp only [hv,← Finset.sum_smul,smul_smul]
  unfold G g
  rw [coefficient,sum_pair hθ hℓ hs hf]

theorem axisRemainder_mem (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (a : Axis) : orient a (remainderOp p s G) ∈ lineSpan p := by
  have h := (lineSpan p).sub_mem (axis_replacement hh hu hs hG a).derivative_span
    (axisRecovered_mem p s G a)
  simpa only [add_sub_cancel_left] using h

theorem axis_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) (a : Axis) :
    (yangianFlow p).Generates
      (vector p 0 (axis_replacement hh hu hs (kernel_symmetric hθ ℓ f) a).in_span)
      (coefficient p θ ℓ • vector p 0 (currentAxis_mem p a 0) +
        vector p 0 (axisRemainder_mem hh hu hs (kernel_symmetric hθ ℓ f) a)) := by
  have h := (axis_replacement hh hu hs (kernel_symmetric hθ ℓ f) a).generates
  rw [vector_add p 0 (axisRecovered_mem p _ _ a)
    (axisRemainder_mem hh hu hs (kernel_symmetric hθ ℓ f) a),
    axisRecovered_vector p hθ hℓ hs hf] at h
  exact h

def rootPrimitive (hh : p.h = 0) (hu : p.U ≠ 0) (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    LineHilbert p :=
  vector p 0 (axis_replacement hh hu (kernel_covers hθ hℓ anchor_support)
    (kernel_symmetric hθ ℓ anchor) .z).in_span

def rootResidual (hh : p.h = 0) (hu : p.U ≠ 0) (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    LineHilbert p :=
  vector p 0 (axisRemainder_mem hh hu (kernel_covers hθ hℓ anchor_support)
    (kernel_symmetric hθ ℓ anchor) .z)

def rootError (p : Model) (θ : ℝ → ℝ) (ℓ : ℝ) :=
  (coefficient p θ ℓ - 1) • lineCurrent p .spin 0

theorem root_error_bound (p : Model) (hθ : Cutoff θ) {m : ℕ} (hm : (m:ℝ)+1 ≤ ℓ) :
    ‖rootError p θ ℓ‖ ≤ tailCost p * bandRate p ^ m * ‖lineCurrent p .spin 0‖ := by
  rw [rootError,norm_smul]
  exact mul_le_mul_of_nonneg_right (coefficient_error p hθ hm) (norm_nonneg _)

theorem root_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    (yangianFlow p).Generates (rootPrimitive hh hu hθ hℓ)
      (lineCurrent p .spin 0 + rootResidual hh hu hθ hℓ + rootError p θ ℓ) := by
  have h := axis_generator hh hu hθ hℓ
    (kernel_covers hθ hℓ anchor_support) anchor_partition .z
  have he : vector p 0 (currentAxis_mem p .z 0) = lineCurrent p .spin 0 :=
    (lineCurrent_at_zero p .spin).symm
  rw [he] at h
  rw [rootError,sub_smul,one_smul]
  have he' (j r v : LineHilbert p) : j + r + (v-j) = v+r := by abel
  rw [he']
  exact h

theorem root_primitive_norm (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    ‖rootPrimitive hh hu hθ hℓ‖ =
      ‖vector p 0 (replacement hh hu (kernel_covers hθ hℓ anchor_support)
        (kernel_symmetric hθ ℓ anchor)).in_span‖ :=
  orient_norm hh .z 0 _ _

theorem root_residual_norm (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    ‖rootResidual hh hu hθ hℓ‖ =
      ‖vector p 0 (remainder_mem hh hu (kernel_covers hθ hℓ anchor_support)
        (kernel_symmetric hθ ℓ anchor))‖ :=
  orient_norm hh .z 0 _ _

end Hubbard.Line.Cubic

module

public import Hubbard.CubicKernel
public import Hubbard.CubicOld

/-!
# The coefficient of the surviving pair in relative coordinates

One can take the quotient by translations by inserting any compactly
supported partition of unity on the barycentre. The resulting current
coefficient is independent of the particular partition.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {s : Finset ℤ} {G : Kernel}
  {θ : ℝ → ℝ} {ℓ : ℝ} {f : ℝ → ℂ}

def offsets (ℓ : ℝ) : Finset ℤ := Finset.Icc (-⌈2*ℓ⌉) ⌈2*ℓ⌉

theorem weight_mem (hθ : Cutoff θ) (hℓ : 0 < ℓ) (r : ℤ)
    (hr : bondWeight θ ℓ r ≠ 0) : r ∈ offsets ℓ := by
  have he := abs_lt.mp (bondWeight_close hθ hℓ r hr)
  have hc := Int.le_ceil (2*ℓ)
  rw [offsets, Finset.mem_Icc]
  constructor
  · exact_mod_cast (show -(⌈2*ℓ⌉ : ℝ) ≤ (r:ℝ) by linarith)
  · exact_mod_cast (show (r:ℝ) ≤ (⌈2*ℓ⌉ : ℝ) by linarith)

theorem pair_tsum (hs : Covers s G) (hG : Symmetric G) (g : ℤ → ℂ) (x : ℤ) :
    pair s G g x = ∑' r : ℤ, F G x (x+r) * (g r + g (r-1)) := by
  let h := fun k => F G x k * (g (k-x)+g (k-x-1))
  have hz (k : ℤ) (hk : k ∉ s) : h k = 0 := by
    have he : F G x k = 0 := by
      by_contra h'
      exact hk (hs.third hG _ _ _ h').1
    simp [h,he]
  rw [pair_symmetric s hG]
  change (∑ k ∈ s, h k) = _
  have he : ∑' k : ℤ, h k = ∑ k ∈ s, h k := tsum_eq_sum hz
  rw [← he, ← (Equiv.addLeft x).tsum_eq h]
  refine tsum_congr fun r => ?_
  simp [h]

def shiftArg (r : ℤ) := (1+(r:ℝ))/3

theorem pair_kernel (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (g : ℤ → ℂ) (x : ℤ) :
    pair s (kernel θ ℓ f) g x =
      ∑ r ∈ offsets ℓ, (bondWeight θ ℓ r:ℂ) * f ((x:ℝ)+shiftArg r) *
        (g r + g (r-1)) := by
  rw [pair_tsum hs (kernel_symmetric hθ ℓ f)]
  simp only [F_kernel,shiftArg]
  apply tsum_eq_sum
  intro r hr
  have h : bondWeight θ ℓ r = 0 := by
    by_contra h
    exact hr (weight_mem hθ hℓ r h)
  simp [h]

/-- A partition inserts one representative per orbit under integer translations. -/
def Partition (f : ℝ → ℂ) : Prop := ∀ z : ℝ, ∑' x : ℤ, f ((x:ℝ) + z) = 1

def anchor (z : ℝ) : ℂ := if ⌊z⌋ = 0 then 1 else 0

theorem anchor_partition : Partition anchor := by
  intro z
  have he (x : ℤ) : anchor ((x:ℝ)+z) = if x = -⌊z⌋ then 1 else 0 := by
    simp only [anchor,Int.floor_intCast_add,eq_neg_iff_add_eq_zero]
  rw [tsum_eq_single (-⌊z⌋)]
  · rw [he,ite_eq_left rfl]
  · intro x hx
    rw [he,ite_eq_right hx]

theorem anchor_support (z : ℝ) (hz : anchor z ≠ 0) : |z| ≤ 1 := by
  have he : ⌊z⌋ = 0 := by
    by_contra h
    exact hz (by simp [anchor,h])
  have h₁ := Int.floor_le z
  have h₂ := Int.lt_floor_add_one z
  rw [he,Int.cast_zero] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem sum_barycentre (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) (r : ℤ) :
    ∑ x ∈ s, (bondWeight θ ℓ r:ℂ) * f ((x:ℝ)+shiftArg r) = (bondWeight θ ℓ r:ℂ) := by
  have hz (x : ℤ) (hx : x ∉ s) :
      (bondWeight θ ℓ r:ℂ) * f ((x:ℝ)+shiftArg r) = 0 := by
    rw [shiftArg,← F_kernel]
    by_contra hn
    exact hx (hs x (x+1) (x+r) hn).1
  have he : ∑' x : ℤ, (bondWeight θ ℓ r:ℂ) * f ((x:ℝ)+shiftArg r) =
      ∑ x ∈ s, (bondWeight θ ℓ r:ℂ) * f ((x:ℝ)+shiftArg r) := tsum_eq_sum hz
  rw [← he, tsum_mul_left, hf (shiftArg r),mul_one]

theorem sum_pair (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) (g : ℤ → ℂ) :
    ∑ x ∈ s, pair s (kernel θ ℓ f) g x =
      ∑ r ∈ offsets ℓ, (bondWeight θ ℓ r:ℂ) * (g r + g (r-1)) := by
  simp only [pair_kernel hθ hℓ hs g]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, sum_barycentre hs hf]

def coefficient (p : Model) (θ : ℝ → ℝ) (ℓ : ℝ) : ℂ :=
  scale p * ∑ r ∈ offsets ℓ,
    (bondWeight θ ℓ r:ℂ) * (densityPair p .spin r + densityPair p .spin (r-1))

theorem recovered_mem (p : Model) (s : Finset ℤ) (G : Kernel) :
    recovered p s G ∈ lineSpan p :=
  (lineSpan p).smul_mem _ ((lineSpan p).sum_mem
    (fun x _ => (lineSpan p).smul_mem _ (currentAxis_mem p .x x)))

theorem vector_currentX (p : Model) (x : ℤ) :
    vector p 0 (currentAxis_mem p .x x) = vector p 0 (currentAxis_mem p .x 0) := by
  rw [← vector_translate_zero p (currentAxis_mem p .x 0) x]
  exact vector_congr _ _ _ _ (by rw [translate_currentAxis,zero_add])

theorem recovered_vector (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) :
    vector p 0 (recovered_mem p s (kernel θ ℓ f)) =
      coefficient p θ ℓ • vector p 0 (currentAxis_mem p .x 0) := by
  let G := kernel θ ℓ f
  let g := densityPair p .spin
  let h := fun x => (lineSpan p).smul_mem (pair s G g x) (currentAxis_mem p .x x)
  refine (vector_smul p 0 ((lineSpan p).sum_mem (t := s) (fun x _ => h x))
    (scale p)).trans ?_
  rw [vector_sum p 0 s h]
  have hv (x : ℤ) : vector p 0 (h x) = pair s G g x • vector p 0 (currentAxis_mem p .x 0) := by
    refine (vector_smul p 0 (currentAxis_mem p .x x) (pair s G g x)).trans ?_
    rw [vector_currentX]
  simp only [hv,← Finset.sum_smul,smul_smul]
  unfold G g
  rw [coefficient,sum_pair hθ hℓ hs hf]

theorem remainder_mem (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) : remainderOp p s G ∈ lineSpan p := by
  have h := (lineSpan p).sub_mem (replacement hh hu hs hG).derivative_span
    (recovered_mem p s G)
  simpa only [add_sub_cancel_left] using h

/-- Exact replacement of the current at zero momentum with no old spins.
The two remaining terms are a finite primitive and the explicit local
residual from (cdiff). -/
theorem quotient_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hs : Covers s (kernel θ ℓ f)) (hf : Partition f) :
    (yangianFlow p).Generates
      (vector p 0 (replacement hh hu hs (kernel_symmetric hθ ℓ f)).in_span)
      (coefficient p θ ℓ • vector p 0 (currentAxis_mem p .x 0) +
        vector p 0 (remainder_mem hh hu hs (kernel_symmetric hθ ℓ f))) := by
  have h := (replacement hh hu hs (kernel_symmetric hθ ℓ f)).generates
  rw [vector_add p 0 (recovered_mem p _ _)
    (remainder_mem hh hu hs (kernel_symmetric hθ ℓ f)),recovered_vector p hθ hℓ hs hf] at h
  exact h

end Hubbard.Line.Cubic

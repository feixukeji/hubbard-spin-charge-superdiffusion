module

public import Hubbard.CubicShift
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmetric three-site cutoff of Section 5

Only evenness, the plateau, the support and the amplitude enter the
algebraic and endpoint arguments. Smoothness can be imposed independently.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

structure Cutoff (θ : ℝ → ℝ) : Prop where
  even (x : ℝ) : θ (-x) = θ x
  plateau (x : ℝ) : |x| ≤ 1 → θ x = 1
  outside (x : ℝ) : 2 ≤ |x| → θ x = 0
  bounded (x : ℝ) : |θ x| ≤ 1

def phi (θ : ℝ → ℝ) (u v : ℝ) := θ u * θ v * θ (v-u)

def center (i j k : ℤ) : ℝ := ((i:ℝ)+j+k)/3

def kernel (θ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → ℂ) : Kernel :=
  fun i j k => (phi θ (((j:ℝ)-i)/ℓ) (((k:ℝ)-i)/ℓ) : ℂ) * f (center i j k)

variable {θ : ℝ → ℝ} {ℓ : ℝ} {f : ℝ → ℂ}

theorem kernel_eq (θ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → ℂ) (i j k : ℤ) :
    kernel θ ℓ f i j k =
      ((θ (((j:ℝ)-i)/ℓ) * θ (((k:ℝ)-i)/ℓ) * θ (((k:ℝ)-j)/ℓ) : ℝ) : ℂ) *
        f (center i j k) := by
  rw [kernel,phi,← sub_div,sub_sub_sub_cancel_right]

theorem kernel_sub (θ : ℝ → ℝ) (ℓ : ℝ) (f g : ℝ → ℂ) :
    kernel θ ℓ (f-g) = kernel θ ℓ f - kernel θ ℓ g := by
  funext i j k
  simp only [kernel,Pi.sub_apply,mul_sub]

theorem kernel_symmetric (hθ : Cutoff θ) (ℓ : ℝ) (f : ℝ → ℂ) :
    Symmetric (kernel θ ℓ f) := by
  have he (i j : ℤ) : θ (((i:ℝ)-j)/ℓ) = θ (((j:ℝ)-i)/ℓ) := by
    rw [← hθ.even, ← neg_div,neg_sub]
  constructor
  · intro i j k
    rw [kernel_eq,kernel_eq,he i j,show center i j k = center j i k by unfold center; ring]
    simp only [Complex.ofReal_mul]
    ac_rfl
  · intro i j k
    rw [kernel_eq,kernel_eq,he i k,he j k,
      show center i j k = center k i j by unfold center; ring]
    simp only [Complex.ofReal_mul]
    ac_rfl

theorem Cutoff.close (hθ : Cutoff θ) (hℓ : 0 < ℓ) (x : ℝ) (hx : θ (x/ℓ) ≠ 0) :
    |x| < 2 * ℓ := by
  by_contra! hn
  exact hx (hθ.outside _ (by rw [abs_div,abs_of_pos hℓ,le_div_iff₀ hℓ]; exact hn))

theorem kernel_support (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    {i j k : ℤ} (h : kernel θ ℓ f i j k ≠ 0) :
    |(j:ℝ)-i| < 2*ℓ ∧ |(k:ℝ)-i| < 2*ℓ ∧ |(k:ℝ)-j| < 2*ℓ ∧ f (center i j k) ≠ 0 := by
  rw [kernel_eq] at h
  refine ⟨hθ.close hℓ _ ?_,hθ.close hℓ _ ?_,hθ.close hℓ _ ?_,?_⟩ <;>
    intro he <;> exact h (by simp [he])

def window (r ℓ : ℝ) : Finset ℤ := Finset.Icc (-⌈r+2*ℓ⌉-1) ⌈r+2*ℓ⌉

theorem kernel_covers (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    {r : ℝ} (hf : ∀ t, f t ≠ 0 → |t| ≤ r) :
    Covers (window r ℓ) (kernel θ ℓ f) := by
  intro i j k hij
  obtain ⟨h₁,h₂,_,h₃⟩ := kernel_support hθ hℓ hij
  have h₀ := abs_le.mp (hf _ h₃)
  have h₄ := abs_lt.mp h₁
  have h₅ := abs_lt.mp h₂
  have hc := Int.le_ceil (r+2*ℓ)
  unfold center at h₀
  have hlow : -⌈r+2*ℓ⌉ ≤ i := by
    exact_mod_cast (show -(⌈r+2*ℓ⌉ : ℝ) ≤ (i:ℝ) by linarith)
  have hhigh : i ≤ ⌈r+2*ℓ⌉ := by
    exact_mod_cast (show (i:ℝ) ≤ (⌈r+2*ℓ⌉ : ℝ) by linarith)
  simp only [window,Finset.mem_Icc]
  omega

/-- The endpoint weight expressed in a single relative coordinate. -/
def bondWeight (θ : ℝ → ℝ) (ℓ : ℝ) (r : ℤ) := phi θ (1/ℓ) (r/ℓ)

theorem F_kernel (θ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → ℂ) (x r : ℤ) :
    F (kernel θ ℓ f) x (x+r) =
      (bondWeight θ ℓ r : ℂ) * f ((x:ℝ) + (1+(r:ℝ))/3) := by
  have he : center x (x+1) (x+r) = (x:ℝ) + (1+(r:ℝ))/3 := by
    unfold center
    push_cast
    ring
  simp only [F,kernel,bondWeight,he,Int.cast_add,Int.cast_one,add_sub_cancel_left]

theorem bondWeight_one (hθ : Cutoff θ) (hℓ : 1 ≤ ℓ) (r : ℤ)
    (hr : |(r:ℝ)| ≤ ℓ-1) : bondWeight θ ℓ r = 1 := by
  have hl : 0 < ℓ := by linarith
  have ht (x : ℝ) (h : |x| ≤ ℓ) : θ (x/ℓ) = 1 := by
    apply hθ.plateau
    rwa [abs_div,abs_of_pos hl,div_le_iff₀ hl,one_mul]
  rw [bondWeight,phi,← sub_div,ht 1 (by simpa using hℓ),ht _ (by linarith),
    ht _ (by rw [abs_le]; constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]),
    one_mul,one_mul]

theorem bondWeight_le (hθ : Cutoff θ) (ℓ : ℝ) (r : ℤ) : |bondWeight θ ℓ r| ≤ 1 := by
  rw [bondWeight,phi,abs_mul,abs_mul]
  have h : ∀ x y : ℝ, |θ x| * |θ y| ≤ 1 := fun x y =>
    (mul_le_mul (hθ.bounded x) (hθ.bounded y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul (h _ _) (hθ.bounded _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem bondWeight_close (hθ : Cutoff θ) (hℓ : 0 < ℓ) (r : ℤ)
    (hr : bondWeight θ ℓ r ≠ 0) : |(r:ℝ)| < 2 * ℓ :=
  hθ.close hℓ _ (fun he => hr (by simp [bondWeight,phi,he]))

end Hubbard.Line.Cubic

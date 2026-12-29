module

public import Hubbard.CubicOrderedKernel
public import Hubbard.CubicGain
public import Hubbard.CubicLayerCount

/-!
# Averaging a fixed order and collision layer

The denominator is the number of candidate scales. The filter omits
inactive summands without changing that denominator. Spatial translations
act on the whole triple, including the coordinate differentiated in the
leading term.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

def activeWidths (K : ℕ) (ε d a₀ : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range K).filter fun j => a₀ ≤ dyadic (width K ε d j) n

def avgKernel (lead : Bool) (σ : TripleOrder) (K : ℕ) (ε d a₀ : ℝ) (n : ℕ) : Triple → ℝ :=
  (K : ℝ)⁻¹ • ∑ j ∈ activeWidths K ε d a₀ n, orderedKernel lead σ (width K ε d j) n

variable {K n j : ℕ} {ε d a₀ : ℝ}

theorem width_pos (K : ℕ) (hε : 0 < ε) (hd : 0 < d) (j : ℕ) : 0 < width K ε d j :=
  (mul_pos (fraction_pos K hε) hd).trans_le (width_lower K hε.le hd.le j)

theorem card_activeWidths (K : ℕ) (ε d a₀ : ℝ) (n : ℕ) :
    (activeWidths K ε d a₀ n).card ≤ K :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)

theorem jet_finset_sum {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type*}
    (s : Finset α) {f : α → (ι → ℝ) → ℝ} (h : ∀ a, ContDiff ℝ ∞ (f a)) (w : List ι) :
    jet w (∑ a ∈ s, f a) = ∑ a ∈ s, jet w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    by_cases hw : w = []
    · rw [hw,jet_nil]
    · exact jet_const w 0 hw
  | insert a s ha ih =>
    have hs : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
      rw [show (∑ i ∈ s, f i) = (fun x => ∑ i ∈ s, f i x) by ext; simp]
      exact ContDiff.sum fun i _ => h i
    rw [Finset.sum_insert ha,Finset.sum_insert ha,jet_add (h a) hs,ih]

theorem partialAt_translate {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (h : ∀ x t, f (fun i => x i + t) = f x) (i : ι) (x : ι → ℝ) (t : ℝ) :
    partialAt i f (fun j => x j + t) = partialAt i f x := by
  have he : (fun y => f (y + fun _ => t)) = f := funext fun y => h y t
  change fderiv ℝ f (x + fun _ => t) _ = fderiv ℝ f x _
  rw [← fderiv_comp_add_right,he]

theorem jet_translate {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (h : ∀ x t, f (fun i => x i + t) = f x) (w : List ι) (x : ι → ℝ) (t : ℝ) :
    jet w f (fun i => x i + t) = jet w f x := by
  induction w generalizing f with
  | nil => exact h x t
  | cons i w ih => exact ih (partialAt i f) (partialAt_translate f h i)

theorem orderedKernel_translate (lead : Bool) (σ : TripleOrder) (ℓ : ℝ) (n : ℕ)
    (x : Triple) (t : ℝ) :
    orderedKernel lead σ ℓ n (fun i => x i + t) = orderedKernel lead σ ℓ n x := by
  have hp (y : Triple) (u : ℝ) : phiTriple ℓ (fun i => y i + u) = phiTriple ℓ y := by
    simp only [phiTriple,Pi.mul_apply,coordCut,add_sub_add_right_eq_sub]
  have hl : leadingFactor lead ℓ (fun i => x i + t) = leadingFactor lead ℓ x := by
    cases lead
    · exact hp x t
    · exact partialAt_translate _ hp 0 x t
  simp only [orderedKernel, add_lt_add_iff_right,fullKernel,Pi.mul_apply,hl,
    layerTriple,layer,zeta,add_sub_add_right_eq_sub]

theorem avgKernel_translate (lead : Bool) (σ : TripleOrder) (K : ℕ) (ε d a₀ : ℝ) (n : ℕ)
    (x : Triple) (t : ℝ) :
    avgKernel lead σ K ε d a₀ n (fun i => x i + t) = avgKernel lead σ K ε d a₀ n x := by
  simp only [avgKernel, Pi.smul_apply, Finset.sum_apply, orderedKernel_translate]

end Hubbard.Line.Cubic

module

public import Hubbard.LineYangianCutoff
public import Hubbard.LineBandProduct

/-!
# The two exact supports of the Yangian derivative

Both the array and its forward difference are supported in the same
closed band. Including the endpoint with zero coefficient avoids an
unrecorded boundary term when summing by parts.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line

open Yangian

def cutBand (pos : Bool) (R : ℕ) : Finset ℤ :=
  if pos then Finset.Icc (R:ℤ) (2*R) else Finset.Icc (-2*(R:ℤ)) (-R)

def cutWeight (pos : Bool) (R : ℕ) (r : ℤ) : ℂ :=
  weightDiff (yangianCutoff R) (if pos then (r-1).toNat else (-r).toNat)

def forward (v : ℤ → ℂ) (r : ℤ) := v (r+1) - v r

variable (pos : Bool) {R : ℕ}

theorem card_cutBand (R : ℕ) : (cutBand pos R).card = R + 1 := by
  cases pos <;> simp only [cutBand, Bool.false_eq_true, ↓reduceIte, Int.card_Icc] <;> omega

theorem cutBand_diameter {x : ℤ} (hx : x ∈ cutBand pos R) :
    R ≤ x.natAbs ∧ x.natAbs ≤ 2 * R := by
  cases pos <;> simp only [cutBand, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx <;> omega

theorem cutBand_sign {x y : ℤ} (hx : x ∈ cutBand pos R) (hy : y ∈ cutBand pos R) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  cases pos <;> simp only [cutBand, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx hy <;>
    omega

theorem cutWeight_nonzero (hr : 0 < R) {r : ℤ} (h : cutWeight pos R r ≠ 0) :
    r ∈ cutBand pos R ∧ r-1 ∈ cutBand pos R := by
  let m := if pos then (r-1).toNat else (-r).toNat
  change yangianCutoff R m - yangianCutoff R (m+1) ≠ 0 at h
  have h₁ : R ≤ m := by
    by_contra! hn
    exact h (sub_eq_zero.mpr ((yangianCutoff_one hr hn.le).trans
      (yangianCutoff_one hr hn).symm))
  have h₂ : m < 2*R := by
    by_contra! hn
    exact h (sub_eq_zero.mpr ((yangianCutoff_zero hr hn).trans
      (yangianCutoff_zero hr (by omega)).symm))
  cases pos <;> simp only [m, cutBand, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_Icc] at h₁ h₂ ⊢ <;> omega

theorem cutWeight_zero (hr : 0 < R) (r : ℤ) (h : r ∉ cutBand pos R) :
    cutWeight pos R r = 0 :=
  by_contra fun hn => h (cutWeight_nonzero pos hr hn).1

theorem cutWeight_succ_zero (hr : 0 < R) (r : ℤ) (h : r ∉ cutBand pos R) :
    cutWeight pos R (r+1) = 0 := by
  by_contra hn
  exact h (by simpa using (cutWeight_nonzero pos hr hn).2)

theorem forward_cutWeight_zero (hr : 0 < R) (r : ℤ) (h : r ∉ cutBand pos R) :
    forward (cutWeight pos R) r = 0 := by
  rw [forward, cutWeight_succ_zero pos hr r h, cutWeight_zero pos hr r h, sub_zero]

theorem norm_cutWeight_le_one (R : ℕ) (r : ℤ) : ‖cutWeight pos R r‖ ≤ 1 := by
  rw [cutWeight, norm_weightDiff]
  exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

theorem norm_forward_cutWeight_le_two (R : ℕ) (r : ℤ) :
    ‖forward (cutWeight pos R) r‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (norm_cutWeight_le_one pos R (r+1))
    (norm_cutWeight_le_one pos R r)).trans_eq (by norm_num))

/-- Reindex each branch of the physical generator by its actual displacement. -/
theorem sum_cutWeight {V : Type*} [AddCommMonoid V] [Module ℂ V] (hr : 0 < R)
    (f : ℤ → V) :
    ∑ r ∈ cutBand pos R, cutWeight pos R r • f r =
      ∑ i ∈ Finset.range (2*R), weightDiff (yangianCutoff R) (i+1) •
        f (if pos then (i:ℤ)+1+1 else -((i:ℤ)+1)) := by
  let g (i : ℕ) : ℤ := if pos then (i:ℤ)+1+1 else -((i:ℤ)+1)
  have he (i : ℕ) : cutWeight pos R (g i) = weightDiff (yangianCutoff R) (i+1) := by
    unfold cutWeight
    congr 1
    cases pos <;> simp only [g, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hinj : Function.Injective g := by
    intro i j h
    cases pos <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h <;> omega
  let S := (Finset.range (2*R)).image g
  let F (r : ℤ) := cutWeight pos R r • f r
  have hs : ∑ r ∈ S, F r = ∑ r ∈ cutBand pos R, F r := by
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := cutBand pos R)) ?_).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := S)) ?_).symm
    · intro r h hr'
      have hz : cutWeight pos R r = 0 := by
        by_contra hne
        obtain ⟨h₁,h₂⟩ := cutWeight_nonzero pos hr hne
        apply hr'
        cases pos
        · refine Finset.mem_image.mpr ⟨(-r-1).toNat, ?_, ?_⟩
          all_goals simp only [cutBand, Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc,
            g, Finset.mem_range] at h₁ h₂ ⊢; omega
        · refine Finset.mem_image.mpr ⟨(r-2).toNat, ?_, ?_⟩
          all_goals simp only [cutBand, ↓reduceIte, Finset.mem_Icc, g, Finset.mem_range]
            at h₁ h₂ ⊢; omega
      exact (congrArg (· • f r) hz).trans (zero_smul _ _)
    · intro r _ hr'
      exact (congrArg (· • f r) (cutWeight_zero pos hr r hr')).trans (zero_smul _ _)
  rw [← show (∑ r ∈ S, F r) = ∑ r ∈ cutBand pos R, cutWeight pos R r • f r from hs]
  rw [show S = _ from rfl, Finset.sum_image hinj.injOn]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • f (g i)) (he i)

/-- The summation by parts used on the right endpoint, in the original
multiplication order. -/
theorem cutWeight_summation_by_parts {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hr : 0 < R) (f : ℤ → V) :
    ∑ r ∈ cutBand pos R, cutWeight pos R r • (f (r-1) - f r) =
      ∑ r ∈ cutBand pos R, forward (cutWeight pos R) r • f r := by
  simp only [smul_sub, forward, sub_smul, Finset.sum_sub_distrib]
  congr 1
  let D := cutBand pos R
  let g (r : ℤ) := r-1
  let F (r : ℤ) := cutWeight pos R (r+1) • f r
  have he : ∑ r ∈ D.image g, F r = ∑ r ∈ D, F r := by
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := D)) ?_).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := D.image g)) ?_).symm
    · intro r _ h
      have hn : r+1 ∉ D := fun ha =>
        h (Finset.mem_image.mpr ⟨r+1, ha, by dsimp [g]; omega⟩)
      simp only [F, cutWeight_zero pos hr (r+1) hn, zero_smul]
    · intro r _ h
      simp only [F, cutWeight_succ_zero pos hr r h, zero_smul]
  rw [Finset.sum_image (by intro x _ y _ h; unfold g at h; omega)] at he
  simpa only [g, F, D, sub_add_cancel] using he

end Hubbard.Line

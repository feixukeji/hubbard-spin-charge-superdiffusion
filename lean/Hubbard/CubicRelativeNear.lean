module

public import Hubbard.CubicRelativeKernel
public import Hubbard.CubicFarSplit
public import Hubbard.CubicOrderedSupport

/-!
# Support of the finite differences and the leading derivatives

At a boundary point the derivative of a smooth cutoff may be tested
against the closed support of the cutoff. For an old-site displacement
we use both adjacent old configurations in the spacing estimate.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ} {f : Profile m} {d ℓ : ℝ}
  {θ : ℝ → ℝ}

theorem Separated.diff_near (hd : Separated g d f) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : diff (unpacked θ ℓ f t) 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  by_cases he : unpacked θ ℓ f t 0 r s = 0
  · rw [diff,he,sub_zero] at h
    apply hd.unpacked_near hθ hℓ h
    intro i
    fin_cases i <;> norm_num
  · apply hd.unpacked_near hθ hℓ he
    intro i
    fin_cases i <;> norm_num

theorem Separated.rawOff_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : rawOff ℓ f t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [rawOff,off] at h
  split at h
  · contradiction
  · exact hd.diff_near gevreyCutoff_cutoff hℓ r s t (right_ne_zero_of_mul h)

theorem Separated.rawLast_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : rawLast ℓ f t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [rawLast,lastCoeff] at h
  split at h
  · exact hd.diff_near gevreyCutoff_cutoff hℓ r s t h
  · contradiction

theorem Separated.rawOld_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (i : Fin m) (r s : ℤ) (t : OldSites m) (h : rawOld ℓ f i t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [rawOld,ordered] at h
  split at h
  · apply hd.unpacked_near_of_support (.step f i) gevreyCutoff_cutoff hℓ h
    intro j
    fin_cases j <;> norm_num
  · contradiction

theorem Separated.leading_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : leading ℓ f t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  by_cases he : unpacked gevreyCutoff ℓ (Cubic.partialAt none f) t 0 r s = 0
  · rw [leading,he,mul_zero,add_zero] at h
    have hp : leadingFactor true ℓ (positions 0 r s) ≠ 0 := by
      intro hz
      exact (left_ne_zero_of_mul h) (congrArg Complex.ofReal hz |>.trans Complex.ofReal_zero)
    have hb : diameter ((0:ℤ):ℝ) r s ≤ 2*ℓ := (leadingFactor_support hℓ hp).1
    simp only [diameter,max_le_iff] at hb
    refine hd.nearby hℓ.le (.inl (right_ne_zero_of_mul h)) ![0,r,s] ?_
    intro i
    refine near_center hℓ.le hb.1.1 hb.1.2 ?_
    fin_cases i <;> norm_num
  · apply (hd.partialAt none).unpacked_near gevreyCutoff_cutoff hℓ he
    intro i
    fin_cases i <;> norm_num

theorem Separated.newOff_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : newOff ℓ f t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [newOff,offWeight] at h
  split at h
  · contradiction
  · exact hd.leading_near hℓ r s t (right_ne_zero_of_mul h)

theorem Separated.newLast_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (r s : ℤ) (t : OldSites m) (h : newLast ℓ f t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [newLast,lastWeight] at h
  split at h
  · exact hd.leading_near hℓ r s t h
  · contradiction

theorem Separated.oldLeading_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (i : Fin m) (r s : ℤ) (t : OldSites m) (h : oldLeading ℓ f i t 0 r s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,r,s] := by
  rw [oldLeading,ordered] at h
  split at h
  · apply (hd.partialAt (some i)).unpacked_near gevreyCutoff_cutoff hℓ h
    intro j
    fin_cases j <;> norm_num
  · contradiction

theorem Separated.bondStep_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (s : ℤ) (t : OldSites m) (h : bondStep (unpacked gevreyCutoff ℓ f t) 0 s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,s] := by
  by_cases he : F (unpacked gevreyCutoff ℓ f t) 0 s = 0
  · rw [bondStep,he,zero_sub,neg_ne_zero,F] at h
    apply hd.unpacked_near gevreyCutoff_cutoff hℓ h
    intro i
    fin_cases i <;> norm_num
  · rw [F] at he
    apply hd.unpacked_near gevreyCutoff_cutoff hℓ he
    intro i
    fin_cases i <;> norm_num

theorem Separated.bondLast_near (hd : Separated g d f) (hℓ : 0 < ℓ)
    (s : ℤ) (t : OldSites m) (h : bondLast (unpacked gevreyCutoff ℓ f t) 0 s ≠ 0) :
    Nearby g (d-2*ℓ-3) t ![0,s] := by
  by_cases he : F (unpacked gevreyCutoff ℓ f t) 0 s = 0
  · rw [bondLast,he,sub_zero,F] at h
    apply hd.unpacked_near gevreyCutoff_cutoff hℓ h
    intro i
    fin_cases i
    · norm_num
    · right
      right
      change |(s:ℝ)-((s+1:ℤ):ℝ)| ≤ 2
      push_cast
      rw [abs_le]
      constructor <;> linarith
  · rw [F] at he
    apply hd.unpacked_near gevreyCutoff_cutoff hℓ he
    intro i
    fin_cases i <;> norm_num

end Hubbard.Line.Cubic

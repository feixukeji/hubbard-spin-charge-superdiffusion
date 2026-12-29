module

public import Hubbard.CubicContactBound

/-!
# Size and support of the unanchored relative kernel

The displacement of an old coordinate is allowed in the support test.
The estimates apply at contact and for a single lattice displacement
of either endpoint of the new current.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g j : ℕ} {f F' : Profile m} {M d ℓ : ℝ} {θ : ℝ → ℝ}
  {x y z : ℤ} {t : OldSites m}

theorem Cutoff.phi_bound (hθ : Cutoff θ) (x y : ℝ) : |phi θ x y| ≤ 1 := by
  have h := mul_le_mul (hθ.bounded x) (hθ.bounded y) (abs_nonneg _) zero_le_one
  rw [one_mul] at h
  rw [phi,abs_mul,abs_mul]
  exact (mul_le_mul h (hθ.bounded _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem GridBound.unpacked_row (hf : GridBound none f M) (hθ : Cutoff θ) (ℓ : ℝ)
    (x y z : ℤ) (B : Finset (OldSites m)) :
    ∑ t ∈ B, ‖unpacked θ ℓ f t x y z‖^2 ≤ M^2 := by
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (hf.slice B (center x y z))
  rw [unpacked,kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
    (hθ.phi_bound _ _) (norm_nonneg _)).trans_eq (one_mul _)) _

theorem near_center (hℓ : 0 ≤ ℓ) (h₁ : |(y:ℝ)-x| ≤ 2*ℓ) (h₂ : |(z:ℝ)-x| ≤ 2*ℓ)
    {w : ℤ}
    (hw : |(w:ℝ)-x| ≤ 2 ∨ |(w:ℝ)-y| ≤ 2 ∨ |(w:ℝ)-z| ≤ 2) :
    |(w:ℝ) - center x y z| ≤ 2*ℓ+2 := by
  simp only [abs_le,center] at *
  rcases hw with h|h|h <;> constructor <;> linarith

def SliceSupport (f F' : Profile m) : Prop :=
  ∀ t z, slice F' t z ≠ 0 → slice f t z ≠ 0 ∨ ∃ i, slice (oldStep i f) t z ≠ 0

theorem SliceSupport.self (f : Profile m) : SliceSupport f f :=
  fun _ _ h => .inl h

theorem SliceSupport.step (f : Profile m) (i : Fin m) : SliceSupport f (oldStep i f) :=
  fun _ _ h => .inr ⟨i,h⟩

theorem Separated.unpacked_near_of_support (hd : Separated g d f)
    (hs : SliceSupport f F') (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (h : unpacked θ ℓ F' t x y z ≠ 0) (u : Fin j → ℤ)
    (hu : ∀ i, |(u i:ℝ)-x| ≤ 2 ∨ |(u i:ℝ)-y| ≤ 2 ∨ |(u i:ℝ)-z| ≤ 2) :
    Nearby g (d-2*ℓ-3) t u := by
  obtain ⟨h₁,h₂,_,h₄⟩ := kernel_support hθ hℓ (f := slice F' t) (i := x) (j := y)
    (k := z) h
  exact hd.nearby hℓ.le (hs t _ h₄) u fun i =>
    near_center hℓ.le h₁.le h₂.le (hu i)

theorem Separated.unpacked_near (hd : Separated g d f) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (h : unpacked θ ℓ f t x y z ≠ 0) (u : Fin j → ℤ)
    (hu : ∀ i, |(u i:ℝ)-x| ≤ 2 ∨ |(u i:ℝ)-y| ≤ 2 ∨ |(u i:ℝ)-z| ≤ 2) :
    Nearby g (d-2*ℓ-3) t u :=
  hd.unpacked_near_of_support (.self _) hθ hℓ h u hu

theorem Separated.ordered_bound (hd : Separated g d f) (hs : SliceSupport f F')
    (hθ : Cutoff θ) (hℓ : 1 ≤ ℓ) (hf : GridBound none F' M) :
    TripleBound ℓ d g (fun t => ordered (unpacked θ ℓ F' t)) ((10*ℓ)^2) M := by
  refine ⟨hf.nonneg,?_,fun T hT _ => (Nat.cast_le.mpr (Finset.card_le_card hT)).trans
    (card_double_window hℓ),?_⟩
  · intro r s B
    by_cases hr : 0 < r
    · simpa only [ordered,ite_eq_left hr] using hf.unpacked_row hθ ℓ 0 r s B
    · simp [ordered,hr,sq_nonneg]
  · intro r s t ht
    rw [ordered] at ht
    split at ht
    · apply hd.unpacked_near_of_support hs hθ (by linarith) ht
      intro i
      fin_cases i <;> norm_num
    · contradiction

theorem Separated.F_bound (hd : Separated g d f) (hs : SliceSupport f F')
    (hθ : Cutoff θ) (hℓ : 1 ≤ ℓ) (hf : GridBound none F' M) :
    PairBound ℓ d g (fun t => F (unpacked θ ℓ F' t)) (10*ℓ) M := by
  refine ⟨hf.nonneg,fun s B => hf.unpacked_row hθ ℓ 0 (0+1) s B,
    fun T hT _ => (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (card_window hℓ),?_⟩
  intro s t ht
  rw [F] at ht
  apply hd.unpacked_near_of_support hs hθ (by linarith) ht
  intro i
  fin_cases i <;> norm_num

end Hubbard.Line.Cubic

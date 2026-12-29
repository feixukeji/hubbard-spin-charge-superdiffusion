module

public import Hubbard.CubicFarScale
public import Hubbard.CubicCovariant
public import Hubbard.GevreyCutoff

/-!
# Smooth removal of near collisions before the Taylor expansion

The cutoff is evaluated on the three actual sites, including the
unshifted current position when the coefficient is a difference.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {m : ℕ} {u ℓ M : ℝ} {G : OldSites m → Kernel} {t : OldSites m}
  {x y z : ℤ} {f : Profile m}

def retain (u : ℝ) (G : OldSites m → Kernel) : OldSites m → Kernel :=
  fun t x y z => (zeta gevreyCutoff u x y z : ℂ) * G t x y z

theorem retain_support (hu : 0 < u) (h : retain u G t x y z ≠ 0) :
    G t x y z ≠ 0 ∧ u < minGap x y z := by
  refine ⟨right_ne_zero_of_mul h,?_⟩
  by_contra! he
  exact h (by simp only [retain,zeta_zero gevreyCutoff_cutoff hu he,Complex.ofReal_zero,zero_mul])

theorem discarded_support (hu : 0 < u) (h : (G-retain u G) t x y z ≠ 0) :
    G t x y z ≠ 0 ∧ minGap x y z < 2*u := by
  constructor
  · intro he
    exact h (by simp [retain,he])
  by_contra! he
  exact h (by simp [retain,zeta_one gevreyCutoff_cutoff hu he])

theorem retain_le (u : ℝ) (G : OldSites m → Kernel) (t : OldSites m) (x y z : ℤ) :
    ‖retain u G t x y z‖ ≤ ‖G t x y z‖ := by
  have hz := zeta_unit gevreyCutoff_cutoff gevreyCutoff_nonneg u x y z
  rw [retain,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2

theorem discarded_le (u : ℝ) (G : OldSites m → Kernel) (t : OldSites m) (x y z : ℤ) :
    ‖(G-retain u G) t x y z‖ ≤ ‖G t x y z‖ := by
  have hz := zeta_unit gevreyCutoff_cutoff gevreyCutoff_nonneg u x y z
  simp only [Pi.sub_apply,retain,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hz.1)

theorem phi_unit (x y : ℝ) : |phi gevreyCutoff x y| ≤ 1 := by
  simp only [phi,abs_mul]
  have h := gevreyCutoff_cutoff.bounded
  exact mul_le_one₀ (mul_le_one₀ (h x) (abs_nonneg _) (h y)) (abs_nonneg _) (h _)

theorem unpacked_value (hf : ∀ x, |f x| ≤ M) (ℓ : ℝ) (t : OldSites m) (x y z : ℤ) :
    ‖unpacked gevreyCutoff ℓ f t x y z‖ ≤ M := by
  simp only [unpacked,kernel,slice,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (phi_unit ..)).trans (hf _)

theorem off_value (hf : ∀ x, |f x| ≤ M) (ℓ : ℝ) (t : OldSites m) (x y z : ℤ) :
    ‖off (unpacked gevreyCutoff ℓ f t) x y z‖ ≤ 2*M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  unfold off
  split
  · rw [norm_zero]
    positivity
  have hs : ‖sign x y‖ ≤ 1 := by unfold sign; split_ifs <;> simp
  rw [norm_mul,diff,two_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((norm_sub_le ..).trans
    (add_le_add (unpacked_value hf ..) (unpacked_value hf ..)))

theorem oldStep_value (hf : ∀ x, |f x| ≤ M) (i : Fin m) (x : Option (Fin m) → ℝ) :
    |oldStep i f x| ≤ 2*M := by
  rw [oldStep,two_mul]
  exact (abs_sub ..).trans (add_le_add (hf _) (hf _))

theorem ordered_value (hf : ∀ x, |f x| ≤ M) (ℓ : ℝ) (t : OldSites m) (x y z : ℤ) :
    ‖ordered (unpacked gevreyCutoff ℓ f t) x y z‖ ≤ M := by
  unfold ordered
  split
  · exact unpacked_value hf .. 
  · rw [norm_zero]
    exact (abs_nonneg _).trans (hf 0)

theorem retain_separated (hu : 1 ≤ u) (h : retain u G t 0 y z ≠ 0) :
    y ≠ 0 ∧ y ≠ 1 ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ y := by
  have hg := hu.trans_lt (retain_support (zero_lt_one.trans_le hu) h).2
  simp only [Int.cast_zero,minGap,sub_zero,lt_min_iff] at hg
  obtain ⟨⟨hy,hz⟩,he⟩ := hg
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro hc <;> subst_vars <;> norm_num at *

theorem crossSpin_product (hx : z ≠ x) (hy : z ≠ y) :
    crossSpin x y z = COp x y * spinAxis .y z := by
  apply jordan_of_commute
  rw [COp_eq_axis]
  exact ((spin_comm hx.symm _ _).mul_left (spin_comm hy.symm _ _)).sub_left
    ((spin_comm hx.symm _ _).mul_left (spin_comm hy.symm _ _))

theorem jsSpin_product (hx : z ≠ x) (hx' : z ≠ x+1) (hy : z ≠ y) :
    jsSpin z x y = JSOp x y * spinAxis .y z := by
  apply jordan_of_commute
  rw [JSOp_eq_axis]
  exact ((current_spin_comm hx hx' _ _).mul_left (spin_comm hy.symm _ _)).sub_left
    ((current_spin_comm hx hx' _ _).mul_left (spin_comm hy.symm _ _))

theorem crossCurrent_product (hy : y ≠ x) (hy' : y ≠ x+1) (hz : z ≠ x) (hz' : z ≠ x+1) :
    crossCurrent y z x = COp y z * currentAxis .y x := by
  apply jordan_of_commute
  rw [COp_eq_axis]
  exact ((current_spin_comm hy hy' _ _).symm.mul_left
    (current_spin_comm hz hz' _ _).symm).sub_left
      ((current_spin_comm hy hy' _ _).symm.mul_left (current_spin_comm hz hz' _ _).symm)

end Hubbard.Line.Cubic

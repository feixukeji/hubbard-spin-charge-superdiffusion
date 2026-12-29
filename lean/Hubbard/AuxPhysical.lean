module

public import Hubbard.AuxSplit
public import Hubbard.YangianCAR

/-!
# Splitting the physical Hubbard auxiliary matrix

For finite ordered sets of sites, the bonds retained in `Y` are specified
separately. The cut is implemented by taking the union of the two internal
bond sets. The ordered spin pairs still range over the whole union of sites.
All rotation and commutation laws used in `T_split` are derived from CAR.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxPhysical
open Spin AuxSplit
open Yangian (E E_lie lie_product)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Ring A] [Algebra ℂ A]

/-! ## Covariance of sums and products under one rotation generator -/

section
variable {P X W : Vec A}

private lemma rotation_lie (h : Rotates P X) (a b : Fin 3) :
    ⁅P a, X b⁆ = Complex.I • (if b = nextAxis a then X (prevAxis a)
      else if b = prevAxis a then -X (nextAxis a) else 0) := h a b

private lemma rotates_zero (P : Vec A) : Rotates P 0 := by
  intro a b
  simp [AuxSplit.comm]

private lemma rotates_add (hx : Rotates P X) (hw : Rotates P W) : Rotates P (X + W) := by
  intro a b
  change ⁅P a, (X + W) b⁆ = _
  simp only [Pi.add_apply, lie_add, rotation_lie hx, rotation_lie hw]
  split_ifs <;> module

private lemma rotates_sub (hx : Rotates P X) (hw : Rotates P W) : Rotates P (X - W) := by
  intro a b
  change ⁅P a, (X - W) b⁆ = _
  simp only [Pi.sub_apply, lie_sub, rotation_lie hx, rotation_lie hw]
  split_ifs <;> module

private lemma rotates_smul (r : ℂ) (hx : Rotates P X) : Rotates P (r • X) := by
  intro a b
  change ⁅P a, (r • X) b⁆ = _
  simp only [Pi.smul_apply, lie_smul, rotation_lie hx]
  split_ifs <;> module

private lemma rotates_sum {κ : Type*} {s : Finset κ} {f : κ → Vec A}
    (hf : ∀ x ∈ s, Rotates P (f x)) : Rotates P (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rotates_zero P
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact rotates_add (hf x (Finset.mem_insert_self ..))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- The derivation property suffices, even if `X` and `W` do not commute. -/
theorem rotates_cross (hx : Rotates P X) (hw : Rotates P W) : Rotates P (cross X W) := by
  intro a b
  change ⁅P a, cross X W b⁆ = _
  fin_cases a <;> fin_cases b <;>
    simp [cross, nextAxis, prevAxis, lie_sub, lie_product, rotation_lie hx, rotation_lie hw] <;>
    module

end

/-! ## The Pauli bilinears and the interval observables -/

variable [StarRing A] (c : ι → Spin → A)

/-- `Tᵃ_{xy} = c†_x (σᵃ/2) c_y` in Cartesian order. -/
def bilinear (x y : ι) : Vec A :=
  ![(1/2 : ℂ) • (E c x up y down + E c x down y up),
    (-Complex.I/2) • (E c x up y down - E c x down y up),
    (1/2 : ℂ) • (E c x up y up - E c x down y down)]

def S (x : ι) : Vec A := bilinear c x x
def j (x y : ι) : Vec A := (-Complex.I) • (bilinear c x y - bilinear c y x)
def M (I : Finset ι) : Vec A := ∑ x ∈ I, S c x

def Y [LinearOrder ι] (U : ℝ) (I : Finset ι) (B : Finset (ι × ι)) : Vec A :=
  (∑ x ∈ I, ∑ y ∈ I, if x < y then cross (S c x) (S c y) else 0) +
    ∑ e ∈ B, (U : ℂ)⁻¹ • j c e.1 e.2

theorem S_z (x : ι) : S c x 2 = spinZ c x := rfl

theorem j_z (x y : ι) : j c x y 2 = spinCurrent c x y := by
  simp [j, bilinear, spinCurrent, flux]
  module

variable {c} {I I₁ I₂ : Finset ι} {B B₁ B₂ : Finset (ι × ι)}

/-! ## The total spin action from the CAR matrix-unit commutator -/

omit [Algebra ℂ A] in
private lemma sum_E_lie (hc : CAR c) {x y : ι} (hx : x ∈ I) (hy : y ∈ I) (r s t u : Spin) :
    ⁅∑ z ∈ I, E c z r z s, E c x t y u⁆ =
      (if s = t then E c x r y u else 0) - (if r = u then E c x t y s else 0) := by
  classical
  rw [sum_lie]
  simp_rw [E_lie hc, ite_and, Finset.sum_sub_distrib]
  simp [hx, hy]

set_option maxHeartbeats 1000000 in
theorem M_rotates_bilinear (hc : CAR c) {x y : ι} (hx : x ∈ I) (hy : y ∈ I) :
    Rotates (M c I) (bilinear c x y) := by
  intro a b
  change ⁅M c I a, bilinear c x y b⁆ = _
  fin_cases a <;> fin_cases b <;>
    simp [M, S, bilinear, nextAxis, prevAxis, -Yangian.E_diag, Finset.sum_apply,
      ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_lie, lie_smul,
      add_lie, sub_lie, lie_add, lie_sub, sum_E_lie hc hx hy] <;>
    match_scalars <;> ring_nf <;> simp [neg_div]

theorem M_rotates_M (hc : CAR c) (I : Finset ι) : Rotates (M c I) (M c I) :=
  rotates_sum fun _ hx => M_rotates_bilinear hc hx hx

theorem M_rotates_j (hc : CAR c) {x y : ι} (hx : x ∈ I) (hy : y ∈ I) :
    Rotates (M c I) (j c x y) :=
  rotates_smul _ (rotates_sub (M_rotates_bilinear hc hx hy) (M_rotates_bilinear hc hy hx))

theorem M_rotates_Y [LinearOrder ι] (hc : CAR c) (U : ℝ)
    (hb : ∀ e ∈ B, e.1 ∈ I ∧ e.2 ∈ I) : Rotates (M c I) (Y c U I B) := by
  unfold Y
  apply rotates_add
  · refine rotates_sum fun x hx => rotates_sum fun y hy => ?_
    split
    · exact rotates_cross (M_rotates_bilinear hc hx hx) (M_rotates_bilinear hc hy hy)
    · exact rotates_zero _
  · exact rotates_sum fun e he => rotates_smul _ (M_rotates_j hc (hb e he).1 (hb e he).2)

/-! ## Commutation across disjoint site sets -/

private lemma bilinear_comm (hc : CAR c) {x y z w : ι} (hyz : y ≠ z) (hxw : x ≠ w) :
    Separated (bilinear c x y) (bilinear c z w) := by
  classical
  intro a b
  rw [commute_iff_lie_eq]
  fin_cases a <;> fin_cases b <;>
    simp [bilinear, -Yangian.E_diag, smul_lie, lie_smul, add_lie, sub_lie, lie_add, lie_sub,
      E_lie hc, hyz, hxw]

/-- Test locality against any element commuting with the internal bilinears. -/
private def Supported (c : ι → Spin → A) (I : Finset ι) (X : Vec A) : Prop :=
  ∀ t : A, (∀ x ∈ I, ∀ y ∈ I, ∀ a, Commute t (bilinear c x y a)) → ∀ a, Commute t (X a)

private theorem supported_M (c : ι → Spin → A) (I : Finset ι) : Supported c I (M c I) := by
  intro t ht a
  rw [M, Finset.sum_apply]
  exact Commute.sum_right _ _ _ fun x hx => ht x hx x hx a

private theorem supported_Y [LinearOrder ι] (c : ι → Spin → A) (U : ℝ)
    (hb : ∀ e ∈ B, e.1 ∈ I ∧ e.2 ∈ I) : Supported c I (Y c U I B) := by
  intro t ht a
  simp only [Y, Pi.add_apply, Finset.sum_apply]
  apply Commute.add_right
  · refine Commute.sum_right _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy => ?_
    split
    · unfold cross S
      exact ((ht x hx x hx _).mul_right (ht y hy y hy _)).sub_right
        ((ht x hx x hx _).mul_right (ht y hy y hy _))
    · exact Commute.zero_right _
  · refine Commute.sum_right _ _ _ fun e he => ?_
    obtain ⟨hx, hy⟩ := hb e he
    simp only [j, Pi.smul_apply, Pi.sub_apply]
    exact (((ht _ hx _ hy a).sub_right (ht _ hy _ hx a)).smul_right _).smul_right _

private theorem separated {X W : Vec A} (hc : CAR c) (hd : Disjoint I₁ I₂)
    (hx : Supported c I₁ X) (hw : Supported c I₂ W) : Separated X W := by
  have ne {x y : ι} (h₁ : x ∈ I₁) (h₂ : y ∈ I₂) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hd h₁ (h ▸ h₂)
  intro a b
  refine hw (X a) (fun z hz w hzw d => ?_) b
  exact (hx _ (fun x h₁ y h₂ e =>
    (bilinear_comm hc (ne h₂ hz) (ne h₁ hzw) e d).symm) a).symm

/-! ## Ordered pairs and the cut -/

theorem cross_M (c : ι → Spin → A) (I₁ I₂ : Finset ι) :
    cross (M c I₁) (M c I₂) = ∑ x ∈ I₁, ∑ y ∈ I₂, cross (S c x) (S c y) := by
  funext a
  simp only [M, cross, Finset.sum_apply, Finset.sum_mul_sum, Finset.sum_sub_distrib]

variable [LinearOrder ι]

private lemma sites_disjoint (hlt : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) : Disjoint I₁ I₂ :=
  Finset.disjoint_left.mpr fun x hx hy => (hlt x hx x hy).false

private theorem ordered_union {D : Type*} [AddCommGroup D]
    (hlt : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) (f : ι → ι → D) :
    (∑ x ∈ I₁ ∪ I₂, ∑ y ∈ I₁ ∪ I₂, if x < y then f x y else 0) =
      (∑ x ∈ I₁, ∑ y ∈ I₁, if x < y then f x y else 0) +
      (∑ x ∈ I₂, ∑ y ∈ I₂, if x < y then f x y else 0) +
      ∑ x ∈ I₁, ∑ y ∈ I₂, f x y := by
  have h₁₂ : (∑ x ∈ I₁, ∑ y ∈ I₂, if x < y then f x y else 0) =
      ∑ x ∈ I₁, ∑ y ∈ I₂, f x y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ite_eq_left (hlt x hx y hy)
  have h₂₁ : (∑ x ∈ I₂, ∑ y ∈ I₁, if x < y then f x y else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ite_eq_right (hlt y hy x hx).not_gt
  simp only [Finset.sum_union (sites_disjoint hlt), Finset.sum_add_distrib, h₁₂, h₂₁]
  abel

/-- Only the spin-pair sum produces a cross term at the cut. -/
theorem Y_union (c : ι → Spin → A) (U : ℝ)
    (hlt : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y)
    (h₁ : ∀ e ∈ B₁, e.1 ∈ I₁ ∧ e.2 ∈ I₁) (h₂ : ∀ e ∈ B₂, e.1 ∈ I₂ ∧ e.2 ∈ I₂) :
    Y c U (I₁ ∪ I₂) (B₁ ∪ B₂) =
      Y c U I₁ B₁ + Y c U I₂ B₂ + cross (M c I₁) (M c I₂) := by
  have hd : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun e he₁ he₂ =>
    Finset.disjoint_left.mp (sites_disjoint hlt) (h₁ e he₁).1 (h₂ e he₂).1
  unfold Y
  rw [ordered_union hlt (fun x y => cross (S c x) (S c y)), Finset.sum_union hd, cross_M]
  abel

/-- Lemma (split) for the physical CAR observables. The ordered spin product
includes pairs crossing the cut; the current uses only the specified internal bonds. -/
theorem T_split (hc : CAR c) (U : ℝ) (hlt : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y)
    (h₁ : ∀ e ∈ B₁, e.1 ∈ I₁ ∧ e.2 ∈ I₁) (h₂ : ∀ e ∈ B₂, e.1 ∈ I₂ ∧ e.2 ∈ I₂)
    (k : ℕ) (hk : k ≤ 3) :
    T (M c (I₁ ∪ I₂)) (Y c U (I₁ ∪ I₂) (B₁ ∪ B₂)) k =
      ∑ s ∈ Finset.range (k + 1),
        T (M c I₁) (Y c U I₁ B₁) s * T (M c I₂) (Y c U I₂ B₂) (k - s) := by
  have hd := sites_disjoint hlt
  have hm : M c (I₁ ∪ I₂) = M c I₁ + M c I₂ := Finset.sum_union hd
  rw [hm, Y_union c U hlt h₁ h₂]
  have m₁ := supported_M c I₁
  have m₂ := supported_M c I₂
  have y₁ := supported_Y c U h₁
  have y₂ := supported_Y c U h₂
  exact AuxSplit.T_split (separated hc hd m₁ m₂) (separated hc hd y₁ m₂)
    (separated hc hd m₁ y₂) (separated hc hd y₁ y₂) (M_rotates_M hc I₁) (M_rotates_M hc I₂)
    (M_rotates_Y hc U h₁) (M_rotates_Y hc U h₂) k hk

end Hubbard.AuxPhysical

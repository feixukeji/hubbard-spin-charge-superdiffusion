module

public import Hubbard.YangianDJ

/-!
# Transverse currents and the derivative of a weighted bilocal spin

For an arbitrary finite graph, collect the derivative by the bond that
carries the current. The two endpoints of a bond give differences of the
coefficients, keeping the product order at coincident sites.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {c : ι → Spin → A} {x y : ι}

theorem J_S_commute (h : CAR c) {a b z : ι} (ha : a ≠ z) (hb : b ≠ z) (s t : Spin) :
    Commute (J c a b s) (S c z t) := by
  classical
  rw [commute_iff_lie_eq]
  simp [J, S, smul_lie, sub_lie, E_lie h, ha, hb]

theorem S_cross_J (h : CAR c) {a b z : ι} (ha : a ≠ z) (hb : b ≠ z) :
    cross (S c z) (J c a b) = -JS3 c a b z := by
  rw [cross, JS3, cross, ← (J_S_commute h ha hb down up).eq,
    ← (J_S_commute h ha hb up down).eq, ← smul_neg, neg_sub]

variable [DecidableEq ι]

/-- The contribution of the oriented bond (a,b) to the spin derivative. -/
def edgeJ (c : ι → Spin → A) (a b z : ι) (s : Spin) :=
  (if b = z then J c a b s else 0) - (if a = z then J c a b s else 0)

theorem bond_S (h : CAR c) (a b z : ι) (s : Spin) :
    Complex.I • ⁅-bond c a b, S c z s⁆ = edgeJ c a b z s := by
  have he (x y : ι) (r : Spin) : hop c x y r = E c x r y r := rfl
  cases s <;>
    simp only [bond, neg_lie, add_lie, he, S, E_lie h, edgeJ, J, opp, and_true,
      and_false, ite_false, reduceCtorEq] <;>
    split_ifs <;> subst_vars <;> module

theorem transverse_continuity (h : CAR c) (I : Finset ι) (B : Finset (ι × ι))
    (U μ : ℝ) (z : ι) (s : Spin) :
    Complex.I • ⁅hamiltonian c I B U μ 0, S c z s⁆ =
      ∑ e ∈ B, edgeJ c e.1 e.2 z s := by
  simp only [hamiltonian, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
    sub_lie, add_lie, smul_lie, sum_lie, interaction_S h, charge_S h,
    Finset.sum_const_zero, smul_zero, add_zero]
  rw [neg_lie, sum_lie, ← Finset.sum_neg_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [← neg_lie, bond_S h]

omit [StarRing A] in
lemma cross_derivative (H : A) (u v : Spin → A) :
    Complex.I • ⁅H, cross u v⁆ =
      cross (fun s => Complex.I • ⁅H, u s⁆) v + cross u (fun s => Complex.I • ⁅H, v s⁆) := by
  simp only [cross, lie_smul, lie_sub, lie_product, smul_mul_assoc, mul_smul_comm]
  module

omit [StarRing A] in
lemma cross_sum_left {κ : Type*} (B : Finset κ) (u : κ → Spin → A) (v : Spin → A) :
    cross (fun s => ∑ e ∈ B, u e s) v = ∑ e ∈ B, cross (u e) v := by
  simp only [cross, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]

omit [StarRing A] in
lemma cross_sum_right {κ : Type*} (B : Finset κ) (u : Spin → A) (v : κ → Spin → A) :
    cross u (fun s => ∑ e ∈ B, v e s) = ∑ e ∈ B, cross u (v e) := by
  simp only [cross, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

theorem dC3 (h : CAR c) (I : Finset ι) (B : Finset (ι × ι)) (U μ : ℝ) (x y : ι) :
    Complex.I • ⁅hamiltonian c I B U μ 0, C3 c x y⁆ =
      ∑ e ∈ B, (cross (edgeJ c e.1 e.2 x) (S c y) +
        cross (S c x) (edgeJ c e.1 e.2 y)) := by
  rw [C3, cross_derivative, Finset.sum_add_distrib]
  simp_rw [transverse_continuity h]
  exact congrArg₂ (· + ·) (cross_sum_left B (fun e => edgeJ c e.1 e.2 x) _)
    (cross_sum_right B _ (fun e => edgeJ c e.1 e.2 y))

theorem edgeJ_left (a b x y : ι) (c : ι → Spin → A) :
    cross (edgeJ c a b x) (S c y) =
      (if b = x then JS3 c a b y else 0) - (if a = x then JS3 c a b y else 0) := by
  unfold edgeJ JS3
  split_ifs <;> simp [cross]
  module

theorem edgeJ_right (a b x y : ι) (c : ι → Spin → A) :
    cross (S c x) (edgeJ c a b y) =
      (if b = y then cross (S c x) (J c a b) else 0) -
      (if a = y then cross (S c x) (J c a b) else 0) := by
  unfold edgeJ
  split_ifs <;> simp [cross]
  module

/-- One bond, after summing over either of the two differentiated sites. -/
def edgeTerm (c : ι → Spin → A) (w : ι → ι → ℂ) (a b z : ι) :=
  (w b z - w a z) • JS3 c a b z + (w z b - w z a) • cross (S c z) (J c a b)

variable [Fintype ι]

def bilocal (c : ι → Spin → A) (w : ι → ι → ℂ) := ∑ x, ∑ y, w x y • C3 c x y

theorem d_bilocal_edge (c : ι → Spin → A) (w : ι → ι → ℂ) (a b : ι) :
    (∑ x, ∑ y, w x y • (cross (edgeJ c a b x) (S c y) +
        cross (S c x) (edgeJ c a b y))) = ∑ z, edgeTerm c w a b z := by
  simp only [edgeJ_left, edgeJ_right, smul_add, smul_sub, smul_ite, smul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  rw [Finset.sum_comm (f := fun x y => if b = x then w x y • JS3 c a b y else 0),
    Finset.sum_comm (f := fun x y => if a = x then w x y • JS3 c a b y else 0)]
  simp only [Fintype.sum_ite_eq, edgeTerm, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem d_bilocal (h : CAR c) (B : Finset (ι × ι)) (U μ : ℝ) (w : ι → ι → ℂ) :
    Complex.I • ⁅hamiltonian c Finset.univ B U μ 0, bilocal c w⁆ =
      ∑ e ∈ B, ∑ z, edgeTerm c w e.1 e.2 z := by
  simp only [bilocal, lie_sum, lie_smul, Finset.smul_sum]
  simp_rw [smul_comm Complex.I (w _ _), dC3 h, Finset.smul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := B)]
  exact Finset.sum_congr rfl fun _ _ => d_bilocal_edge c w _ _

end Hubbard.Yangian

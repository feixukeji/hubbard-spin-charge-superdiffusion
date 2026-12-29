module

public import Hubbard.AuxRebuildLocal

/-!
# The Hermitian tiles in degrees zero, one and two

The only possible supports are single sites and (in degree two) retained
nearest-neighbour bonds. Reflection drops the entire vector part of the
quadratic single-site tile.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxRebuild
open AuxSplit AuxPhysical AuxTile AuxHermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_zero : reflect (0 : Mat A) = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_one : reflect (1 : Mat A) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

omit [StarModule ℂ A] in
theorem herm_zero : herm (0 : Mat A) = 0 := herm_fixed reflect_zero

variable {L l r k : ℕ} (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

theorem reflect_W' (l r k : ℕ) : reflect (W' c U B l r k) = W' c U B l r k := by
  unfold W'
  split
  · exact reflect_herm _
  · exact reflect_zero

omit [StarModule ℂ A] in
theorem W'_empty (h : r ≤ l) (k : ℕ) : W' c U B l r k = 0 := by
  simp [W', W_empty c U B h, herm_zero]

omit [StarModule ℂ A] in
theorem intervalT_empty (h : r ≤ l) (k : ℕ) :
    intervalT c U B l r k = if k = 0 then 1 else 0 := by
  have hs : sites L l r = ∅ := by ext x; simp [sites]; omega
  have hb : bonds L B l r = ∅ := by ext e; simp [bonds]; omega
  have hz : Z (0 : Vec A) = 0 := by funext a; simp [Z, AuxSplit.comm]
  have hv : V (0 : Vec A) = 0 := by funext a; simp [V]
  have ht : intervalT c U B l r = T 0 0 := by simp [intervalT, hs, hb, M, Y]
  rw [ht]
  match k with
  | 0 => rfl
  | 1 => simp [T]
  | 2 => simp [T, expTwo]
  | 3 => simp [T, expThree, logThree, hz, hv, dot]
  | _ + 4 => rfl

omit [StarModule ℂ A] in
theorem W_single (l : ℕ) : W c U B l (l+1) = intervalT c U B l (l+1) := by
  have he : Finset.Ioo l (l+1) = ∅ := by ext m; simp
  funext k
  rw [W_eq c U B (Nat.lt_succ_self l), he, Finset.sum_empty, sub_zero]

omit [StarModule ℂ A] in
theorem intervalT_single (x : Fin L) :
    intervalT c U B x.val (x.val+1) = T (S c x) 0 := by
  have hs : sites L x.val (x.val+1) = {x} := by
    ext y
    simp [sites, Fin.ext_iff]
    omega
  have hb : bonds L B x.val (x.val+1) = ∅ := by ext e; simp [bonds]; omega
  simp [intervalT, hs, hb, M, Y]

variable {c}

theorem W_low_fixed (hc : CAR c) (l r k : ℕ) (hk : k ≤ 1) :
    reflect (W c U B l r k) = W c U B l r k := by
  by_cases h : r ≤ l
  · rw [W_empty c U B h, reflect_zero]
  by_cases h₁ : r = l+1
  · subst r
    rw [W_single, intervalT]
    exact low_fixed _ _ _ k hk
  rw [W_short U B hc (k := k) (by omega) (by omega), reflect_zero]

omit [StarModule ℂ A] in
theorem W'_short (hc : CAR c) (h : max 1 k < r-l) : W' c U B l r k = 0 := by
  unfold W'
  split
  · next hk => rw [W_short U B hc hk h, herm_zero]
  · rfl

variable (c)

omit [StarModule ℂ A] in
theorem W'_single_zero (x : Fin L) : W' c U B x.val (x.val+1) 0 = 1 := by
  rw [W', ite_eq_left (by decide), W_single, intervalT_single, T, herm_fixed reflect_one]

theorem W'_single_one (x : Fin L) : W' c U B x.val (x.val+1) 1 = aux (S c x) := by
  rw [W', ite_eq_left (by decide), W_single, intervalT_single, T]
  exact herm_fixed (by rw [reflect_aux, spin_fixed])

theorem W'_single_two (x : Fin L) :
    W' c U B x.val (x.val+1) 2 = (-1/8 : ℂ) • scalar (dot (S c x) (S c x)) := by
  have hs (a : Fin 3) : star (S c x a) = S c x a := congrFun (spin_fixed c x) a
  have hd : star (dot (S c x) (S c x)) = dot (S c x) (S c x) := by
    simp only [dot, star_sum, star_mul, hs]
  have hv : star (cross (S c x) (S c x)) = -cross (S c x) (S c x) := by
    funext a
    simp only [Pi.star_apply, cross, star_sub, star_mul, hs, Pi.neg_apply, neg_sub]
  rw [W', ite_eq_left (by decide), W_single, intervalT_single, T, expTwo, map_zero,
    smul_zero, zero_add, aux_mul, herm]
  simp only [reflect_smul, reflect_add, reflect_scalar, reflect_aux, hd, hv, map_neg]
  simp
  module

theorem star_j (x y : Fin L) : star (j c x y) = j c x y := by
  have h (i j : Fin L) : star (bilinear c i j) = bilinear c j i := by
    funext a
    fin_cases a <;> simp [bilinear, Yangian.E, Complex.conj_I] <;> module
  rw [j, star_smul, star_sub, h, h]
  simp [Complex.conj_I]
  module

private lemma bonds_pair {x y : Fin L} (hxy : x.val + 1 = y.val) (hb : x.val ∈ B) :
    bonds L B x.val (y.val+1) = {(x,y)} := by
  ext ⟨i,j⟩
  simp only [bonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h
    constructor <;> exact Fin.ext (by omega)
  · rintro ⟨rfl, rfl⟩
    exact ⟨le_rfl, hxy, Nat.lt_succ_self _, hb⟩

variable {c}

omit [StarModule ℂ A] in
theorem W_bond_two (hc : CAR c) {x y : Fin L} (hxy : x.val + 1 = y.val) (hb : x.val ∈ B) :
    W c U B x.val (y.val+1) 2 = (2 * (U : ℂ))⁻¹ • aux (j c x y) := by
  have hcut : Finset.Ioo x.val (y.val+1) = {y.val} := by ext m; simp; omega
  have he (C : Finset ℕ) : W c U C x.val (y.val+1) 2 =
      intervalT c U C x.val (y.val+1) 2 - conv (T (S c x) 0) (T (S c y) 0) 2 := by
    have h : W c U C x.val y.val = T (S c x) 0 := by
      rw [← hxy, W_single, intervalT_single]
    rw [W_eq c U C (by omega), hcut, Finset.sum_singleton, h, intervalT_single]
  have h₀ : W c U ∅ x.val (y.val+1) 2 = 0 :=
    W_missing U hc (z := x.val) le_rfl (by omega) (by simp) 2 (by decide)
  rw [he] at h₀
  rw [he, ← sub_eq_zero.mp h₀]
  have hempty : bonds L ∅ x.val (y.val+1) = ∅ := by ext e; simp [bonds]
  simp only [intervalT, T, expTwo, Y, bonds_pair B hxy hb, hempty, Finset.sum_singleton,
    Finset.sum_empty, add_zero, map_add, map_smul, mul_inv_rev]
  module

/-- The quadratic two-site coefficient is present exactly on a retained bond. -/
theorem W'_bond_two (hc : CAR c) {x y : Fin L} (hxy : x.val + 1 = y.val) :
    W' c U B x.val (y.val+1) 2 =
      if x.val ∈ B then (2 * (U : ℂ))⁻¹ • aux (j c x y) else 0 := by
  rw [W', ite_eq_left (by decide)]
  split
  · next hb =>
    rw [W_bond_two U B hc hxy hb]
    apply herm_fixed
    rw [reflect_smul, reflect_aux, star_j]
    simp
  · next hb =>
    rw [W_missing U hc le_rfl (by omega) hb 2 (by decide), herm_zero]

end Hubbard.AuxRebuild

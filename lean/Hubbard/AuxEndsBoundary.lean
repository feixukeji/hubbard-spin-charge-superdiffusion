module

public import Hubbard.AuxEndsDynamics

/-!
# Endpoint contractions in the derivative of `Z`

Contraction against an endpoint spin leaves only pairs and bonds containing
that endpoint. Keeping the spin factors in their original order gives the
two oppositely oriented cross products in the open-chain identity.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxEnds
open AuxSplit AuxPhysical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `ε_{abc}[Xᵇ,Wᶜ]`, with `ε₀₁₂ = 1`, as a linear map in `W`. -/
def epsComm (X : Vec A) : Vec A →ₗ[ℂ] Vec A where
  toFun W a := ⁅X (nextAxis a), W (prevAxis a)⁆ - ⁅X (prevAxis a), W (nextAxis a)⁆
  map_add' W V := by
    funext a
    simp only [Pi.add_apply, lie_add]
    abel
  map_smul' r W := by
    funext a
    simp only [Pi.smul_apply, lie_smul, smul_sub, RingHom.id_apply]

theorem epsComm_apply (X W : Vec A) (a : Fin 3) :
    epsComm X W a = ⁅X (nextAxis a), W (prevAxis a)⁆ - ⁅X (prevAxis a), W (nextAxis a)⁆ := rfl

private lemma epsComm_sub (X V W : Vec A) :
    epsComm (X - V) W = epsComm X W - epsComm V W := by
  funext a
  simp only [epsComm_apply, Pi.sub_apply, sub_lie]
  abel

private lemma epsComm_smul (r : ℂ) (X W : Vec A) : epsComm (r • X) W = r • epsComm X W := by
  funext a
  simp only [epsComm_apply, Pi.smul_apply, smul_lie, smul_sub]

private lemma epsComm_zero {X W : Vec A} (h : Separated X W) : epsComm X W = 0 := by
  funext a
  rw [epsComm_apply, commute_iff_lie_eq.mp (h _ _), commute_iff_lie_eq.mp (h _ _), sub_self]
  rfl

private lemma epsComm_cross {X W : Vec A} (hx : Rotates X X) (hw : Separated X W) :
    epsComm X (cross X W) = Complex.I • cross X W := by
  have rot (a b : Fin 3) : ⁅X a,X b⁆ = Complex.I • (if b = nextAxis a then X (prevAxis a)
      else if b = prevAxis a then -X (nextAxis a) else 0) := hx a b
  have off (a b) : ⁅X a,W b⁆ = 0 := commute_iff_lie_eq.mp (hw a b)
  funext a
  fin_cases a <;>
    simp [epsComm_apply, cross, nextAxis, prevAxis, lie_sub, Yangian.lie_product, rot, off] <;>
    module

private theorem deriv_Z (H : A) (W : Vec A) :
    dv H (Z W) = Complex.I⁻¹ • epsComm (dv H W) W := by
  funext a
  simp only [dv, Z, Pi.smul_apply, epsComm_apply, AuxSplit.comm, Ring.lie_def, map_smul,
    map_sub, deriv_mul]
  module

variable [StarRing A] {L : ℕ} {c : Fin (L+1) → Spin → A}
  {x y z : Fin (L+1)}

private lemma site_rotates (hc : CAR c) (x : Fin (L+1)) : Rotates (S c x) (S c x) := by
  simpa only [M, Finset.sum_singleton] using M_rotates_M hc {x}

private lemma site_bilinear (hc : CAR c) (hx : z ≠ x) (hy : z ≠ y) :
    Separated (S c z) (bilinear c x y) := by
  intro a b
  rw [commute_iff_lie_eq]
  fin_cases a <;> fin_cases b <;>
    simp [S, bilinear, -Yangian.E_diag, smul_lie, lie_smul, add_lie, sub_lie,
      lie_add, lie_sub, Yangian.E_lie hc, hx, hy]

private lemma site_sep (hc : CAR c) (hx : z ≠ x) : Separated (S c z) (S c x) :=
  site_bilinear hc hx hx

private lemma off_pair (hc : CAR c) (hx : z ≠ x) (hy : z ≠ y) :
    epsComm (S c z) (cross (S c x) (S c y)) = 0 := by
  apply epsComm_zero
  intro a b
  unfold cross
  exact ((site_sep hc hx a _).mul_right (site_sep hc hy a _)).sub_right
    ((site_sep hc hx a _).mul_right (site_sep hc hy a _))

private lemma off_bond (hc : CAR c) (hx : z ≠ x) (hy : z ≠ y) :
    epsComm (S c z) (j c x y) = 0 := by
  apply epsComm_zero
  intro a b
  exact ((site_bilinear hc hx hy a b).sub_right (site_bilinear hc hy hx a b)).smul_right _

private theorem rest (c : Fin (L+1) → Spin → A) (x : Fin (L+1)) :
    total c - S c x = M c (Finset.univ.erase x) :=
  (eq_sub_of_add_eq (Finset.sum_erase_add _ (S c) (Finset.mem_univ x))).symm

theorem separated_rest (hc : CAR c) (x : Fin (L+1)) :
    Separated (S c x) (total c - S c x) := by
  intro a b
  rw [rest, M, Finset.sum_apply]
  exact Commute.sum_right _ _ _ fun y hy => site_sep hc (Finset.mem_erase.mp hy).1.symm a b

private def pairs (c : Fin (L+1) → Spin → A) : Vec A :=
  ∑ x, ∑ y, if x < y then cross (S c x) (S c y) else 0

private theorem pairs_left (hc : CAR c) :
    epsComm (S c 0) (pairs c) = Complex.I • cross (S c 0) (total c - S c 0) := by
  rw [pairs, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [lt_irrefl, ite_false, map_zero, zero_add, rest, M]
    funext a
    simp only [cross, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hn := (Finset.mem_erase.mp hy).1.symm
    rw [ite_eq_left (lt_of_le_of_ne (Fin.zero_le y) hn)]
    exact congrFun (epsComm_cross (site_rotates hc 0) (site_sep hc hn)) a
  · intro x _ hx
    rw [map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    split
    · next h => exact off_pair hc hx.symm ((Fin.zero_le x).trans_lt h).ne
    · exact map_zero _

private theorem pairs_right (hc : CAR c) :
    epsComm (S c (Fin.last L)) (pairs c) =
      Complex.I • cross (total c - S c (Fin.last L)) (S c (Fin.last L)) := by
  rw [pairs, Finset.sum_comm, map_sum, Finset.sum_eq_single_of_mem (Fin.last L) (Finset.mem_univ _)]
  · rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last L))]
    simp only [lt_irrefl, ite_false, map_zero, zero_add, rest, M]
    funext a
    simp only [cross, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hn := (Finset.mem_erase.mp hx).1.symm
    rw [ite_eq_left (lt_of_le_of_ne (Fin.le_last x) hn.symm)]
    have ho := site_sep hc hn
    have he : epsComm (S c (Fin.last L)) (cross (S c x) (S c (Fin.last L))) =
        Complex.I • cross (S c x) (S c (Fin.last L)) := by
      rw [ho.cross_flip, map_neg, epsComm_cross (site_rotates hc _) ho, smul_neg]
    exact congrFun he a
  · intro y _ hy
    rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    split
    · next h => exact off_pair hc (h.trans_le (Fin.le_last y)).ne.symm hy.symm
    · exact map_zero _

/-- The two endpoint bond terms with their relative sign. On a singleton
the sum is empty; on two sites the same bond contributes at both ends. -/
def contacts (c : Fin (L+1) → Spin → A) : Vec A :=
  ∑ e ∈ Chain.openBonds (L+1),
    ((if e.1 = 0 then epsComm (S c 0) (j c e.1 e.2) else 0) -
     (if e.2 = Fin.last L then epsComm (S c (Fin.last L)) (j c e.1 e.2) else 0))

private lemma current_ends (hc : CAR c) (U : ℝ) :
    epsComm (S c 0 - S c (Fin.last L))
        (∑ e ∈ Chain.openBonds (L+1), (U : ℂ)⁻¹ • j c e.1 e.2) =
      (U : ℂ)⁻¹ • contacts c := by
  rw [map_sum, contacts, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hadj : e.1.val + 1 = e.2.val := (Finset.mem_filter.mp he).2
  have hlt : e.1 < e.2 := Fin.lt_def.mpr (by omega)
  rw [map_smul, epsComm_sub]
  congr 1
  refine congrArg₂ (· - ·) ?_ ?_
  · split
    · rfl
    · next h => exact off_bond hc (Ne.symm h) ((Fin.zero_le e.1).trans_lt hlt).ne
  · split
    · rfl
    · next h => exact off_bond hc (hlt.trans_le (Fin.le_last e.2)).ne.symm (Ne.symm h)

/-- The right pair has the order `(M - Sᵣ) × Sᵣ`. Its minus sign comes
from `Sₗ - Sᵣ` in `DY`, as does the right bond's sign in `contacts`. -/
theorem DZ (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    dv (H c U μ) (Z (openY c U)) =
      (2 / (U : ℂ)) • (cross (S c 0) (total c - S c 0) -
        cross (total c - S c (Fin.last L)) (S c (Fin.last L))) +
      (Complex.I⁻¹ * (2 / (U : ℂ)) * (U : ℂ)⁻¹) • contacts c := by
  have ey : openY c U = pairs c +
      ∑ e ∈ Chain.openBonds (L+1), (U : ℂ)⁻¹ • j c e.1 e.2 := rfl
  rw [deriv_Z, DY hc hU μ, epsComm_smul, ey, map_add, current_ends hc, epsComm_sub,
    pairs_left hc, pairs_right hc]
  rw [← smul_sub, smul_comm Complex.I⁻¹ (2 / (U : ℂ)),
    smul_add Complex.I⁻¹, inv_smul_smul₀ Complex.I_ne_zero]
  module

end Hubbard.AuxEnds

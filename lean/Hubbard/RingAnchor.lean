module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting separated anchors in a finite interval

Write `D` for the sum of the margins. An increasing tuple in the interval
of length `L - 2*D` gives a good tuple by inserting the margins of the
blocks in order. The truncated length can be zero. Both counting bounds
use binomial coefficients, including when there are more anchors than sites.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Finset

namespace RingAnchor

variable {L p : ℕ}

open Classical in
def increasing (L p : ℕ) : Finset (Fin p → Fin L) :=
  univ.filter StrictMono

@[simp] theorem mem_increasing (x : Fin p → Fin L) :
    x ∈ increasing L p ↔ StrictMono x := by simp [increasing]

/-- The anchor of block `i` has room for its margin on both sides.
The closed intervals occupied by the blocks are disjoint and ordered. -/
def Good (L : ℕ) (d : Fin p → ℕ) : Finset (Fin p → Fin L) :=
  (increasing L p).filter fun x =>
    (∀ i, d i ≤ (x i).val ∧ (x i).val + d i < L) ∧
    ∀ i j, i < j → (x i).val + d i + d j < (x j).val

@[simp] theorem mem_Good (d : Fin p → ℕ) (x : Fin p → Fin L) :
    x ∈ Good L d ↔ StrictMono x ∧
      (∀ i, d i ≤ (x i).val ∧ (x i).val + d i < L) ∧
      ∀ i j, i < j → (x i).val + d i + d j < (x j).val := by
  rw [Good,mem_filter,mem_increasing]

theorem card_increasing (L p : ℕ) : (increasing L p).card = L.choose p := by
  have hcard {x : Fin p → Fin L} (hx : x ∈ increasing L p) :
      (univ.image x).card = p := by
    rw [card_image_of_injective _ ((mem_increasing x).mp hx).injective,card_univ,Fintype.card_fin]
  calc
    _ = ((univ : Finset (Fin L)).powersetCard p).card := by
      refine card_bij (fun x _ => univ.image x) ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _,hcard hx⟩
      · intro x hx y hy he
        have hmx (i : Fin p) : x i ∈ univ.image x := mem_image_of_mem _ (mem_univ _)
        have hmy (i : Fin p) : y i ∈ univ.image x := by
          rw [he]
          exact mem_image_of_mem _ (mem_univ _)
        exact (orderEmbOfFin_unique (hcard hx) hmx (mem_increasing _ |>.mp hx)).trans
          (orderEmbOfFin_unique (hcard hx) hmy (mem_increasing _ |>.mp hy)).symm
      · intro s hs
        have hc := (mem_powersetCard.mp hs).2
        refine ⟨s.orderEmbOfFin hc,(mem_increasing _).mpr (s.orderEmbOfFin hc).strictMono,?_⟩
        ext z
        simp only [mem_image,mem_univ,true_and]
        exact Set.ext_iff.mp (range_orderEmbOfFin s hc) z
    _ = _ := by rw [card_powersetCard,card_univ,Fintype.card_fin]

theorem card_Good_le (L : ℕ) (d : Fin p → ℕ) :
    (Good L d).card ≤ L.choose p :=
  (card_le_card (filter_subset _ _)).trans_eq (card_increasing L p)

def before (d : Fin p → ℕ) (i : Fin p) := ∑ j ∈ univ with j < i, d j

private theorem before_add_le (d : Fin p → ℕ) (i : Fin p) (s : Finset (Fin p))
    (h : ∀ j, j ≤ i → j ∈ s) : before d i + d i ≤ ∑ j ∈ s, d j := by
  rw [before,add_comm,← sum_insert (by simp : i ∉ univ.filter (fun j => j < i))]
  apply sum_le_sum_of_subset
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact h _ le_rfl
  · exact h _ (mem_filter.mp hj).2.le

private theorem before_total (d : Fin p → ℕ) (i : Fin p) :
    before d i + d i ≤ ∑ j, d j :=
  before_add_le d i univ fun _ _ => mem_univ _

/-- Two copies of each earlier margin and the left half of the current
block are inserted before its anchor. -/
def pack (L : ℕ) (d : Fin p → ℕ) (x : Fin p → Fin (L - 2*∑ j, d j)) (i : Fin p) : Fin L :=
  ⟨(x i).val + 2*before d i + d i,by
    have := before_total d i
    have := (x i).isLt
    omega⟩

theorem pack_good (d : Fin p → ℕ) {x : Fin p → Fin (L - 2*∑ j, d j)}
    (hx : StrictMono x) : pack L d x ∈ Good L d := by
  have hsep (i j : Fin p) (hij : i < j) :
      (pack L d x i).val + d i + d j < (pack L d x j).val := by
    have h := before_add_le d i (univ.filter fun a => a < j)
      (fun a ha => mem_filter.mpr ⟨mem_univ _,ha.trans_lt hij⟩)
    change before d i + d i ≤ before d j at h
    have := Fin.lt_def.mp (hx hij)
    simp only [pack]
    omega
  refine (mem_Good d _).mpr ⟨?_,?_,hsep⟩
  · intro i j hij
    rw [Fin.lt_def]
    have := hsep i j hij
    omega
  · intro i
    have := before_total d i
    have := (x i).isLt
    simp only [pack]
    omega

theorem choose_le_card_Good (L : ℕ) (d : Fin p → ℕ) :
    (L - 2*∑ j, d j).choose p ≤ (Good L d).card := by
  rw [← card_increasing]
  refine card_le_card_of_injOn (pack L d) (fun x hx => pack_good d ((mem_increasing _).mp hx)) ?_
  intro x _ y _ he
  funext i
  have h := congrArg Fin.val (congrFun he i)
  simp only [pack] at h
  exact Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel h))

private theorem pow_loss {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (p : ℕ) :
    x^p - y^p ≤ (p:ℝ) * x^(p-1) * (x-y) := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
  have hx := hy.trans hxy
  have h (i : ℕ) (hi : i ∈ range p) : x^i * y^(p-1-i) ≤ x^(p-1) := by
    have hi' := mem_range.mp hi
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (pow_nonneg hx i)).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le (by omega : i ≤ p-1)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

/-- A bound retaining the factorial denominator, valid for all lengths. -/
theorem card_error (L : ℕ) (d : Fin p → ℕ) :
    |((Good L d).card:ℝ) - (L:ℝ)^p / (p.factorial:ℝ)| ≤
      (p:ℝ) * (2 * (∑ i, (d i:ℝ)) + p) * (L:ℝ)^(p-1) / (p.factorial:ℝ) := by
  let M := L - 2*∑ i, d i
  let m := M - p
  have hu : (Good L d).card * p.factorial ≤ L^p := by
    rw [mul_comm]
    refine (Nat.mul_le_mul_left _ (card_Good_le L d)).trans ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hl : m^p ≤ (Good L d).card * p.factorial := by
    rw [mul_comm]
    refine (Nat.pow_le_pow_left (show m ≤ M+1-p by unfold m; omega) p).trans ?_
    refine (Nat.pow_sub_le_descFactorial M p).trans ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (choose_le_card_Good L d)
  have hf : 0 < (p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hu' : ((Good L d).card:ℝ) ≤ (L:ℝ)^p / p.factorial :=
    (le_div_iff₀ hf).mpr (by exact_mod_cast hu)
  have hl' : (m:ℝ)^p / p.factorial ≤ (Good L d).card :=
    (div_le_iff₀ hf).mpr (by exact_mod_cast hl)
  have hm : (m:ℝ) ≤ L := Nat.cast_le.mpr (by unfold m M; omega)
  have hgap : (L:ℝ) - m ≤ 2 * (∑ i, (d i:ℝ)) + p := by
    rw [sub_le_iff_le_add,← Nat.cast_sum]
    exact_mod_cast (show L ≤ 2 * (∑ i, d i) + p + m by unfold m M; omega)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu')]
  refine (sub_le_sub_left hl' _).trans ?_
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hf.le
  refine (pow_loss (Nat.cast_nonneg m) hm p).trans ?_
  rw [mul_right_comm (p:ℝ) (2 * _ + _)]
  exact mul_le_mul_of_nonneg_left hgap (by positivity)

end RingAnchor

open RingAnchor in
/-- Counting error for ordered, separated anchors with individual margins. -/
theorem ring_anchor_count (L p : ℕ) (hL : 1 ≤ L) (hp : 1 ≤ p) (d : Fin p → ℕ) :
    |((Good L d).card:ℝ) - (L:ℝ)^p / (p.factorial:ℝ)| ≤
      20 * ((p:ℝ)+1)^2 * (1 + ∑ i, (d i:ℝ)) * (L:ℝ)^(p-1) := by
  have hf : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hD : 0 ≤ ∑ i, (d i:ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  refine (card_error L d).trans ((div_le_self (by positivity) hf).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Nat.cast_nonneg (α := ℝ) p
  nlinarith [mul_nonneg h hD,mul_nonneg (sq_nonneg (p:ℝ)) hD]

end Hubbard.Line

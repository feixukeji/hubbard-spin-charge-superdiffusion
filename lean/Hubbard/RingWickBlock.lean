module

public import Hubbard.RingWickOrder
public import Hubbard.RingMixed

/-!
# Absolute position sum of a mixed ordered cumulant

Translate the distinguished factor to the origin. The other factors
have different matrices, but share the radial majorant. Coordinates
outside the block are included in the sum and remain free.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWick
open Finset Fock CARTrace Cumulant RingMixed RingWindow

variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model)
  {A : Fin k → Chain.Space (2*n)}

def block (A : Fin k → Chain.Space (2*n)) (a : Fin k) (t : Finset (Fin k))
    (f : Fin k → Fin (2*n)) :=
  ‖ordered (ringExpect p) (placed A f a) (placed A f) t‖

def rest (A : Fin k → Chain.Space (2*n)) (s : Finset (Fin k)) (b : Bool)
    (f : Fin k → Fin (2*n)) :=
  ‖residual (ringExpect p) (placed A f) s b‖

theorem block_anchor (A : Fin k → Chain.Space (2*n)) (a : Fin k) (t : Finset (Fin k))
    (f : Fin k → Fin (2*n)) :
    block p A a t f = ‖ordered (ringExpect p) (A a)
      (fun i => ringShift (f i - f a) (A i)) t‖ := by
  let X := fun i => ringShift (f i - f a) (A i)
  have hw (s : Finset (Fin k)) : ringShift (-f a) (word (placed A f) s) = word X s := by
    simp only [word,placed,X,map_list_prod,List.map_map,Function.comp_def,
      ← ringShift_add,sub_eq_neg_add]
  have hm : (fun s => ringExpect p (word (placed A f) s)) =
      (fun s => ringExpect p (word X s)) := by
    funext s
    rw [← hw,ringShift_expect]
  have hb : (fun s => ringExpect p (placed A f a * word (placed A f) s)) =
      (fun s => ringExpect p (A a * word X s)) := by
    funext s
    rw [← ringShift_expect p (-f a),map_mul,hw,placed,← ringShift_add,neg_add_cancel,
      ringShift_zero]
  rw [block,ordered,hm,hb]
  rfl

theorem block_le (hA : ∀ i, A i ∈ evenAlg annihilator
      {z | pos (addSite (2*n) z) ∈ box R}) (hb : ∀ i, ‖A i‖ ≤ B)
    (a : Fin k) {t : Finset (Fin k)} (ha : a ∉ t) (f : Fin k → Fin (2*n)) :
    block p A a t f ≤ error p R B (insert a t) a f := by
  let x := fun i => coord (f i - f a)
  let X := fun i => ringShift (f i - f a) (A i)
  have hx (i) : X i ∈ evenAlg annihilator (ringShell n (x i) R) := by
    refine shift_support _ (fun z hz => ?_) (hA i)
    have h := ringShell_mem (coord_mem (f i - f a)) z (R := R) hz
    rw [cast_coord] at h
    exact h
  have hn (i) : ‖X i‖ ≤ B := (StarAlgEquiv.norm_map _ _).le.trans (hb i)
  let D := insert 0 (t.image fun i => (x i).natAbs)
  have hD : D.Nonempty := ⟨0,mem_insert_self ..⟩
  have hw := ringWeight_prod p (S := t) R x (D := D.max' hD)
    (fun i hi => le_max' D _ (mem_insert_of_mem (mem_image_of_mem _ hi)))
  have he := ring_ordered_radius p (S := t) (X := X) (x := x) (R := R) (NeZero.pos n)
    (evenAlg_le (hA a)) (fun i _ => hx i) (D.max'_mem hD)
  have hB := (norm_nonneg _).trans (hb a)
  have hm : ‖A a‖ * ∏ i ∈ t, ‖X i‖ ≤ B^(t.card+1) := by
    refine (mul_le_mul (hb a) (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hn i))
      (prod_nonneg fun _ _ => norm_nonneg _) hB).trans_eq ?_
    rw [prod_const,pow_succ']
  have hp := seamRate_pos p
  have hw' := (show 0 ≤ seamRate p ^ (D.max' hD/(t.card+1) - 2*R) by positivity).trans hw
  rw [block_anchor,error,erase_insert ha]
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hm
    (by positivity) (by positivity)) (cost_nonneg _)).trans_eq ?_)
  dsimp only [ringPrefactor,x]
  ring

theorem block_sum (hA : ∀ i, A i ∈ evenAlg annihilator
      {z | pos (addSite (2*n) z) ∈ box R}) (hb : ∀ i, ‖A i‖ ≤ B)
    (a : Fin k) {t : Finset (Fin k)} (ha : a ∉ t) :
    ∑ f, block p A a t f ≤ Real.exp (spanGrowth p R B * ((t.card:ℝ)+1)^2) *
      ((2*n:ℕ):ℝ)^(k-t.card) := by
  have hB := (norm_nonneg _).trans (hb a)
  have he := sum_error (n := n) p hB R (insert a t) a
  unfold error at he
  rw [erase_insert ha] at he
  have h := sum_le_sum (s := univ) fun f _ => block_le p hA hb a ha f
  unfold error at h
  rw [erase_insert ha] at h
  exact h.trans (he.trans (mul_le_mul_of_nonneg_right
    (ringCumulantCost_exp p hB R _) (by positivity)))

theorem factor_sum (A : Fin k → Chain.Space (2*n)) (a : Fin k) (t v : Finset (Fin k))
    (b : Bool) (hd : Disjoint (insert a t) v) :
    (∑ f, block p A a t f * rest p A v b f) * ((2*n:ℕ):ℝ)^k =
      (∑ f, block p A a t f) * ∑ f, rest p A v b f := by
  apply independent_sum _ _ hd
  · intro f g h
    have ha : placed A f a = placed A g a := by rw [placed,placed,h a (mem_insert_self ..)]
    have ht (i) (hi : i ∈ t) : placed A f i = placed A g i := by
      rw [placed,placed,h i (mem_insert_of_mem hi)]
    rw [block,block,ha,ordered_congr _ _ ht]
  · intro f g h
    have hv (i) (hi : i ∈ v) : placed A f i = placed A g i := by rw [placed,placed,h i hi]
    rw [rest,rest,residual_congr _ _ hv]

end Hubbard.Line.RingWick

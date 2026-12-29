module

public import Hubbard.RingCumulantDecay
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# First span moment of ordered blocks on the physical ring

The linear hull of the chosen representatives together with the origin
majorizes the minimum span over circular cuts. A position can carry its
own local matrix. No symmetry in the position labels is assumed.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset RingWindow

variable (p : Model) {n R k : ℕ} {B : ℝ}

def ringSpan (f : Fin k → ℤ) : ℝ :=
  let s := insert 0 (univ.image f)
  (s.max' (by exact ⟨0,mem_insert_self ..⟩) : ℝ) -
    (s.min' (by exact ⟨0,mem_insert_self ..⟩) : ℝ)

theorem ringSpan_nonneg (f : Fin k → ℤ) : 0 ≤ ringSpan f := by
  unfold ringSpan
  dsimp only
  exact sub_nonneg.mpr (Int.cast_le.mpr (min'_le _ _ (max'_mem _ _)))

theorem ringSpan_le (f : Fin k → ℤ) {D : ℕ} (h : ∀ i, (f i).natAbs ≤ D) :
    ringSpan f ≤ 2*(D:ℝ) := by
  let s := insert 0 (univ.image f)
  have hs : s.Nonempty := ⟨0,mem_insert_self ..⟩
  have hx (x : ℤ) (hx : x ∈ s) : x.natAbs ≤ D := by
    rcases mem_insert.mp hx with rfl|hx
    · simp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  have hb : s.max' hs - s.min' hs ≤ 2*(D:ℤ) := by
    have := hx _ (max'_mem s hs)
    have := hx _ (min'_mem s hs)
    omega
  change (s.max' hs:ℝ) - (s.min' hs:ℝ) ≤ _
  exact_mod_cast hb

def ringSpanWeight (k : ℕ) (x : ℤ) := (1 + 2*|(x:ℝ)|) * ringWeight p k x

theorem ringSpanWeight_summable (k : ℕ) : Summable (ringSpanWeight p k) := by
  have h := (ringWeight_summable p k).add
    ((summable_pow_exp_int 1 (ringExponent_pos p k)).mul_left 2)
  unfold ringSpanWeight
  simpa only [ringWeight,add_mul,one_mul,mul_assoc,pow_one] using h

theorem ringSpan_product (f : Fin k → ℤ) :
    1 + ringSpan f ≤ ∏ i, (1 + 2*|(f i:ℝ)|) := by
  let s := insert 0 (univ.image fun i => (f i).natAbs)
  have hs : s.Nonempty := ⟨0,mem_insert_self ..⟩
  have hu := ringSpan_le f (D := s.max' hs)
    (fun i => le_max' s _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
  have hh (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) : 1 ≤ 1 + 2*|(f i:ℝ)| :=
    le_add_of_nonneg_right (by positivity)
  refine (add_le_add (le_refl (1:ℝ)) hu).trans ?_
  rcases mem_insert.mp (max'_mem s hs) with h|h
  · rw [h,Nat.cast_zero,mul_zero,add_zero]
    exact one_le_prod₀ hh
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  rw [← he,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← prod_erase_mul _ _ hi]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_prod₀ (fun j _ => hh j (mem_univ j)))

def ringSpanCost (R : ℕ) (B : ℝ) (k : ℕ) :=
  ringPrefactor p R B k * (∑' x : ℤ, ringSpanWeight p k x)^k

theorem ring_ordered_span_point {A : Chain.Space (2*n)}
    {X : Fin k → Chain.Space (2*n)} {f : Fin k → ℤ}
    (hn : 0 < n) (ha : A ∈ evenSupp n (box R : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (hx : ∀ i, X i ∈ evenAlg annihilator (ringShell n (f i) R))
    (hx' : ∀ i, ‖X i‖ ≤ B) :
    (1 + ringSpan f) * ‖ordered (ringExpect p) A X univ‖ ≤
      ringPrefactor p R B k * ∏ i, ringSpanWeight p k (f i) := by
  let D := insert 0 (univ.image fun i => (f i).natAbs)
  have hd : D.Nonempty := ⟨0,mem_insert_self ..⟩
  have hw := ringWeight_prod p (S := univ) R f (D := D.max' hd)
    (fun i hi => le_max' D _ (mem_insert_of_mem (mem_image_of_mem _ hi)))
  have he := ring_ordered_radius p (X := X) (x := f) (S := univ)
    hn ha (fun i _ => hx i) (D.max'_mem hd)
  rw [card_univ,Fintype.card_fin] at hw he
  have hB := (norm_nonneg A).trans ha'
  have hnorm : ‖A‖ * ∏ i, ‖X i‖ ≤ B^(k+1) := by
    refine (mul_le_mul ha' (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hx' i))
      (prod_nonneg fun _ _ => norm_nonneg _) hB).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin,pow_succ']
  have hp := seamRate_pos p
  have hw' := (show 0 ≤ seamRate p ^ (D.max' hd/(k+1)-2*R) by positivity).trans hw
  have hb := he.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hnorm
    (by positivity) (by positivity)) (cost_nonneg _))
  refine (mul_le_mul (ringSpan_product f) hb (norm_nonneg _) (prod_nonneg
    (fun _ _ => by positivity))).trans_eq ?_
  simp only [ringSpanWeight,ringPrefactor,prod_mul_distrib]
  ring

theorem ring_ordered_span_sum {A : Chain.Space (2*n)}
    {X : Fin k → ℤ → Chain.Space (2*n)}
    (hn : 0 < n) (ha : A ∈ evenSupp n (box R : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (hx : ∀ i x, x ∈ offsets n → X i x ∈ evenAlg annihilator (ringShell n x R))
    (hx' : ∀ i x, x ∈ offsets n → ‖X i x‖ ≤ B) :
    ∑ f : Fin k → ↥(offsets n), (1 + ringSpan (fun i => (f i).val)) *
      ‖ordered (ringExpect p) A (fun i => X i (f i).val) univ‖ ≤
      ringSpanCost p R B k := by
  refine (sum_le_sum fun f _ => ring_ordered_span_point p (f := fun i => (f i).val)
    (X := fun i => X i (f i).val) hn ha ha' (fun i => hx i _ (f i).property)
    (fun i => hx' i _ (f i).property)).trans ?_
  rw [← mul_sum,← Fintype.prod_sum (fun (_ : Fin k) (x : ↥(offsets n)) =>
    ringSpanWeight p k x.val),prod_const,card_univ,Fintype.card_fin]
  have hw (x : ℤ) : 0 ≤ ringSpanWeight p k x := by
    unfold ringSpanWeight ringWeight
    positivity
  have hs : ∑ x : ↥(offsets n), ringSpanWeight p k x.val ≤ ∑' x : ℤ, ringSpanWeight p k x := by
    rw [Finset.sum_coe_sort]
    exact (ringSpanWeight_summable p k).sum_le_tsum _ (fun x _ => hw x)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun x _ => hw _) hs _)
    (ringPrefactor_nonneg p ((norm_nonneg _).trans ha') _ _)

end Hubbard.Line

module

public import Hubbard.RingMixedSum
public import Hubbard.RingCumulantDecay
public import Hubbard.LineRingWindowSum

/-!
# Summable error for a radial cut

After translation by one distinguished position the other coordinates
are still independent. The product of the individual exponential weights
controls the cost of a gap between successive radii.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing
namespace Hubbard.Line.RingMixed
open Finset RingWindow Cumulant

variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model)

def coord (i : Fin (2*n)) := pos (addSite (2*n) (i+n))

theorem coord_mem (i : Fin (2*n)) : coord i ∈ offsets n := pos_mem_offsets _

theorem cast_coord (i : Fin (2*n)) : (coord i : Fin (2*n)) = i := by
  have h := place_of_pos (n := n) (i + (n : Fin (2*n)))
  simp only [place,Int.cast_add,Int.cast_natCast] at h
  exact add_right_cancel h

theorem coord_cast {x : ℤ} (hx : x ∈ offsets n) : coord (x : Fin (2*n)) = x := by
  simpa only [coord,place,Int.cast_add,Int.cast_natCast] using place_pos hx

theorem coord_zero : coord (0 : Fin (2*n)) = 0 := by
  simpa using coord_cast (n := n) (x := 0) (mem_offsets.mpr (by have := NeZero.pos n; omega))

/- Retain the value at the anchor, and subtract it from every other position. -/
private def relative (a : Fin k) : (Fin k → Fin (2*n)) ≃ (Fin k → Fin (2*n)) where
  toFun f i := if i = a then f i else f i - f a
  invFun g i := if i = a then g i else g i + g a
  left_inv f := by funext i; by_cases hi : i = a <;> simp [hi]
  right_inv g := by funext i; by_cases hi : i = a <;> simp [hi]

theorem relative_sum (t : Finset (Fin k)) (a : Fin k) (ha : a ∉ t)
    (w : Fin (2*n) → ℝ) :
    ∑ f : Fin k → Fin (2*n), ∏ i ∈ t, w (f i - f a) =
      (∑ x, w x)^t.card * ((2*n:ℕ):ℝ)^(k-t.card) := by
  let W := fun (i : Fin k) (x : Fin (2*n)) => if i ∈ t then w x else 1
  calc
    _ = ∑ f, ∏ i, W i (relative a f i) := by
      refine sum_congr rfl fun f _ => ?_
      simp only [W,prod_ite_mem,univ_inter]
      refine prod_congr rfl fun i hi => ?_
      have hia : i ≠ a := by rintro rfl; exact ha hi
      simp only [relative,Equiv.coe_fn_mk,ite_eq_right hia]
    _ = ∑ f : Fin k → Fin (2*n), ∏ i, W i (f i) :=
      Equiv.sum_comp (relative a) (fun f => ∏ i, W i (f i))
    _ = _ := by
      rw [← Fintype.prod_sum W,← prod_mul_prod_compl t]
      have h₁ (i) (hi : i ∈ t) : ∑ x, W i x = ∑ x, w x := by simp [W,hi]
      have h₂ (i) (hi : i ∈ tᶜ) : ∑ x, W i x = ((2*n:ℕ):ℝ) := by
        simp [W,mem_compl.mp hi]
      rw [prod_congr rfl h₁,prod_congr rfl h₂,prod_const,prod_const,card_compl,Fintype.card_fin]

def error (R : ℕ) (B : ℝ) (s : Finset (Fin k)) (a : Fin k) (f : Fin k → Fin (2*n)) :=
  let t := s.erase a
  ringPrefactor p R B t.card * ∏ i ∈ t, ringWeight p t.card (coord (f i - f a))

theorem sum_error (hB : 0 ≤ B) (R : ℕ) (s : Finset (Fin k)) (a : Fin k) :
    ∑ f : Fin k → Fin (2*n), error p R B s a f ≤
      ringCumulantCost p R B (s.erase a).card * ((2*n:ℕ):ℝ)^(k-(s.erase a).card) := by
  let t := s.erase a
  let w := fun i : Fin (2*n) => ringWeight p t.card (coord i)
  have hw : ∑ i, w i ≤ ∑' x : ℤ, ringWeight p t.card x := by
    rw [← sum_cast w]
    refine le_trans (le_of_eq (sum_congr (s₂ := offsets n) (g := ringWeight p t.card)
      rfl fun x hx => ?_)) ((ringWeight_summable p t.card).sum_le_tsum _
        (fun _ _ => (Real.exp_pos _).le))
    exact congrArg (ringWeight p t.card) (coord_cast hx)
  change (∑ f : Fin k → Fin (2*n), ringPrefactor p R B t.card * ∏ i ∈ t, w (f i - f a)) ≤ _
  rw [← mul_sum,relative_sum t a (by simp [t]) w,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun i _ => (Real.exp_pos _).le) hw t.card)
    (ringPrefactor_nonneg p hB R _)) (by positivity)

theorem decay_le_error (hB : 0 ≤ B) (R : ℕ) {s : Finset (Fin k)} {a : Fin k}
    (ha : a ∈ s) (f : Fin k → Fin (2*n)) {D : ℕ}
    (hd : ∀ i ∈ s, (coord (f i - f a)).natAbs ≤ D) :
    seamRate p ^ (D/s.card - 2*R) * (2 * B^s.card) ≤ error p R B s a f := by
  let t := s.erase a
  have ht : t.card + 1 = s.card := card_erase_add_one ha
  have hw := ringWeight_prod p (S := t) R (fun i => coord (f i - f a)) (D := D)
    (fun i hi => hd i (mem_erase.mp hi).2)
  have hp := seamRate_pos p
  rw [← ht]
  refine (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 2*B^(t.card+1))).trans ?_
  have h0 := (show 0 ≤ seamRate p ^ (D/(t.card+1) - 2*R) by positivity).trans hw
  refine (le_mul_of_one_le_left (mul_nonneg h0 (by positivity : (0:ℝ) ≤ 2*B^(t.card+1)))
    (one_le_cost t.card)).trans_eq ?_
  change _ = ringPrefactor p R B t.card * ∏ i ∈ t, ringWeight p t.card (coord (f i - f a))
  unfold ringPrefactor
  ring

end Hubbard.Line.RingMixed

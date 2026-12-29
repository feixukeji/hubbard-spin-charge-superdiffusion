module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered cumulants by the block containing the distinguished first factor

The two moment arrays m and b record ordered products on a set of labels,
respectively without and with the distinguished first factor. Grouping
partitions by its block gives the triangular identity
b(S) = ∑ T ⊆ S, κ(T) m(S∖T). This is also a convenient definition when
the factors do not commute. Exact independence across a split annihilates
the mixed cumulant. A weighted strict-subset estimate controls the cost of
propagating errors through this recursion.
-/

@[expose] public section
noncomputable section

open Finset
namespace Hubbard.Cumulant

variable {ι : Type*} [DecidableEq ι]

def connected (m b : Finset ι → ℂ) : Finset ι → ℂ :=
  Finset.strongInduction (p := fun _ => ℂ) fun S ih =>
    b S - ∑ T ∈ S.ssubsets, (if h : T ⊂ S then ih T h else 0) * m (S \ T)

theorem connected_eq (m b : Finset ι → ℂ) (S : Finset ι) :
    connected m b S = b S - ∑ T ∈ S.ssubsets, connected m b T * m (S \ T) := by
  unfold connected
  rw [Finset.strongInduction_eq]
  refine congrArg (b S - ·) (sum_congr rfl fun T hT => ?_)
  rw [dite_eq_left (mem_ssubsets.mp hT)]

theorem sum_powerset_split (S : Finset ι) {A : Type*} [AddCommMonoid A] (f : Finset ι → A) :
    ∑ T ∈ S.powerset, f T = (∑ T ∈ S.ssubsets, f T) + f S :=
  (sum_erase_add _ _ (mem_powerset.mpr (Subset.refl S))).symm

theorem reconstruct {m : Finset ι → ℂ} (hm : m ∅ = 1) (b : Finset ι → ℂ) (S : Finset ι) :
    (∑ T ∈ S.powerset, connected m b T * m (S \ T)) = b S := by
  rw [sum_powerset_split, sdiff_self, Finset.bot_eq_empty, hm, mul_one, connected_eq m b S]
  ring

theorem unique {m b u : Finset ι → ℂ} (hm : m ∅ = 1)
    (hu : ∀ S, (∑ T ∈ S.powerset, u T * m (S \ T)) = b S) :
    ∀ S, connected m b S = u S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := hu S
    rw [sum_powerset_split, sdiff_self, Finset.bot_eq_empty, hm, mul_one] at h
    rw [connected_eq, ← h]
    have he : (∑ T ∈ S.ssubsets, connected m b T * m (S \ T)) =
        ∑ T ∈ S.ssubsets, u T * m (S \ T) :=
      sum_congr rfl fun T ht => by rw [ih T (mem_ssubsets.mp ht)]
    rw [he, add_sub_cancel_left]

def split (P : Finset ι) (m b : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  b (S ∩ P) * m (S \ P)

/-- A split moment functional has no mixed connected terms. -/
theorem split_connected (P : Finset ι) {m : Finset ι → ℂ} (hm : m ∅ = 1)
    (b : Finset ι → ℂ) (S : Finset ι) :
    connected (split P m m) (split P m b) S =
      if S ⊆ P then connected m b S else 0 := by
  refine unique (u := fun T => if T ⊆ P then connected m b T else 0)
    (m := split P m m) (b := split P m b) (by simp [split,hm]) ?_ S
  intro R
  have he : R.powerset.filter (· ⊆ P) = (R ∩ P).powerset := by
    ext T
    rw [mem_filter, mem_powerset, mem_powerset, subset_inter_iff]
  simp only [ite_mul, zero_mul, ← sum_filter, he]
  rw [split, ← reconstruct hm b (R ∩ P), Finset.sum_mul]
  refine sum_congr rfl fun T ht => ?_
  have hTP := (subset_inter_iff.mp (mem_powerset.mp ht)).2
  have h₁ : (R \ T) ∩ P = (R ∩ P) \ T := by
    ext x
    simp only [mem_inter, mem_sdiff]
    tauto
  have h₂ : (R \ T) \ P = R \ P := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, fun hx => h.2 (hTP hx)⟩,h.2⟩⟩
  rw [split, h₁, h₂, mul_assoc]

theorem split_zero {P S : Finset ι} {m : Finset ι → ℂ} (hm : m ∅ = 1)
    (b : Finset ι → ℂ) (h : ¬ S ⊆ P) :
    connected (split P m m) (split P m b) S = 0 := by
  rw [split_connected P hm, ite_eq_right h]

/-- A factorial majorant, where n counts all labels except the distinguished one. -/
def cost (n : ℕ) : ℝ := 4 ^ n * n.factorial

@[simp] theorem cost_zero : cost 0 = 1 := by simp [cost]

theorem cost_succ (n : ℕ) : cost (n+1) = 4 * ((n:ℝ)+1) * cost n := by
  rw [cost, cost, pow_succ, Nat.factorial_succ]
  push_cast
  ring

theorem one_le_cost (n : ℕ) : 1 ≤ cost n := by
  induction n with
  | zero => rw [cost_zero]
  | succ n ih =>
    rw [cost_succ]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ih

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := zero_le_one.trans (one_le_cost n)

/-- Inserting a label splits the old subsets into two copies. For a proper
old subset T, adding that label multiplies the weight by at most 4|S|. -/
theorem sum_cost (S : Finset ι) : 3 * (∑ T ∈ S.ssubsets, cost T.card) ≤ cost S.card := by
  induction S using Finset.induction_on with
  | empty => simp [ssubsets]
  | @insert i S hi ih =>
    have he := sum_powerset_insert hi (fun T => cost T.card)
    rw [sum_powerset_split, sum_powerset_split S, sum_powerset_split S] at he
    have h : (∑ T ∈ S.ssubsets, cost (insert i T).card) ≤
        (4 * (S.card:ℝ)) * (∑ T ∈ S.ssubsets, cost T.card) := by
      rw [mul_sum]
      refine sum_le_sum fun T ht => ?_
      have ht' := mem_ssubsets.mp ht
      have hcard : (T.card:ℝ)+1 ≤ S.card := by
        exact_mod_cast Nat.succ_le_of_lt (card_lt_card ht')
      rw [card_insert_of_notMem (fun h => hi (ht'.1 h)), cost_succ]
      exact mul_le_mul_of_nonneg_right (by linarith) (cost_nonneg _)
    rw [card_insert_of_notMem hi, cost_succ] at he ⊢
    linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) S.card)]

theorem cost_rec (S : Finset ι) :
    1 + 2 * (∑ T ∈ S.ssubsets, cost T.card) ≤ cost S.card := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,ssubsets]
  have hv : 4 ≤ cost S.card := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr h).ne'
    rw [hn,cost_succ]
    have h₁ : (4:ℝ) ≤ 4*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h₁.trans (le_mul_of_one_le_right (by positivity) (one_le_cost n))
  linarith [sum_cost S]

end Hubbard.Cumulant
module

public import Hubbard.RingMixed

/-!
# The Gibbs square of a weighted sum of ordered words

The two sets of positions are independent. The first word is reversed
and adjointed, and the second word keeps its original order.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMarked
open Finset Thermal

variable {L k : ℕ} (p : Model)

theorem expect_star (X : Chain.Space L) :
    ringExpect p (star X) = star (ringExpect p X) := by
  have h := boltzmann_selfAdjoint (RingWindow.ring_self p L) p.β
  rw [ringExpect,ringExpect,gibbs,gibbs,partition,star_div₀,← Matrix.trace_conjTranspose,
    ← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
    star_mul,h,Matrix.trace_mul_comm]

theorem expect_smul (z : ℂ) (X : Chain.Space L) :
    ringExpect p (z • X) = z * ringExpect p X := by
  rw [ringExpect,ringExpect,gibbs,gibbs,mul_smul_comm,Matrix.trace_smul,
    smul_eq_mul,mul_div_assoc]

theorem norm_expect_square_smul (z : ℂ) (X : Chain.Space L) :
    ‖ringExpect p (star (z • X) * (z • X))‖ =
      ‖z‖^2 * ‖ringExpect p (star X * X)‖ := by
  rw [star_smul,smul_mul_assoc,mul_smul_comm,expect_smul,expect_smul,
    norm_mul,norm_mul,norm_star,sq,mul_assoc]

theorem star_prod (X : Fin k → Chain.Space L) :
    star (List.ofFn X).prod = (List.ofFn fun i => star (X i.rev)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,star_mul,ih,List.ofFn_succ_last
      (f := fun i : Fin (k+1) => star (X i.rev)),List.prod_append,List.prod_singleton]
    simp only [Fin.rev_castSucc,Fin.rev_last]

def pair {α : Type*} (f g : Fin k → α) : Fin (k+k) → α :=
  Fin.append (fun i => f i.rev) g

theorem pair_sum {α : Type*} [Fintype α] (F : (Fin (k+k) → α) → ℝ) :
    ∑ f : Fin k → α, ∑ g : Fin k → α, F (pair f g) = ∑ h, F h := by
  let e : (Fin k → α) ≃ (Fin k → α) :=
    ⟨fun f i => f i.rev,fun f i => f i.rev,by intro f; simp,by intro f; simp⟩
  have h := Equiv.sum_comp (Fin.appendEquiv k k) F
  rw [Fintype.sum_prod_type] at h
  exact (Equiv.sum_comp e (fun f => ∑ g : Fin k → α, F (Fin.append f g))).trans h

def doubled (A : Fin k → Chain.Space L) := pair (fun i => star (A i)) A

variable [NeZero L]

def word (A : Fin k → Chain.Space L) (f : Fin k → Fin L) :=
  (List.ofFn fun i => ringShift (f i) (A i)).prod

def weighted (A : Fin k → Chain.Space L) (w : (Fin k → Fin L) → ℂ) :=
  ∑ f : Fin k → Fin L, w f • word A f

theorem word_pair (A : Fin k → Chain.Space L) (f g : Fin k → Fin L) :
    word (doubled A) (pair f g) = star (word A f) * word A g := by
  unfold word
  rw [List.ofFn_add,List.prod_append,star_prod]
  change (List.ofFn fun i : Fin k =>
      ringShift (pair f g (Fin.castAdd k i)) (doubled A (Fin.castAdd k i))).prod *
    (List.ofFn fun i : Fin k =>
      ringShift (pair f g (Fin.natAdd k i)) (doubled A (Fin.natAdd k i))).prod = _
  simp only [doubled,pair,Fin.append_left,Fin.append_right,map_star]

omit [NeZero L] in
private theorem term_le (X Y : Chain.Space L) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖ringExpect p (star (z • X) * (w • Y))‖ ≤ ‖ringExpect p (star X * Y)‖ := by
  rw [star_smul,smul_mul_assoc,mul_smul_comm,expect_smul,expect_smul,
    norm_mul,norm_mul,norm_star,← mul_assoc]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul hz hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [NeZero L] in
private theorem square_sum_le {ι : Type*} [Fintype ι] (X : ι → Chain.Space L) :
    ‖ringExpect p (star (∑ i, X i) * ∑ i, X i)‖ ≤
      ∑ i, ∑ j, ‖ringExpect p (star (X i) * X j)‖ := by
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,ringExpect_finsetSum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  exact norm_sum_le univ (fun j => ringExpect p (star (X i) * X j))

/-- Arbitrary complex weights of modulus at most one disappear after the
triangle inequality, without any symmetry assumption on their phases. -/
theorem weighted_square_le (A : Fin k → Chain.Space L) (w : (Fin k → Fin L) → ℂ)
    (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖ringExpect p (star (weighted A w) * weighted A w)‖ ≤
      ∑ h : Fin (k+k) → Fin L, ‖ringExpect p (word (doubled A) h)‖ := by
  rw [← pair_sum]
  refine (square_sum_le p (fun f => w f • word A f)).trans
    (sum_le_sum fun f _ => sum_le_sum fun g _ => ?_)
  rw [word_pair]
  exact term_le p _ _ (hw f) (hw g)

end Hubbard.Line.RingMarked

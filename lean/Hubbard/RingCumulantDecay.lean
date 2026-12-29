module

public import Hubbard.RingCumulant
public import Hubbard.RingCumulantExpand
public import Hubbard.LineCurrentClustering
import Mathlib.Tactic.FieldSimp

/-!
# Absolute summability of ordered ring cumulants with one centre fixed

Distribute the decay in the largest radius among the other positions.
The final majorant sums over the whole integer line and is independent
of the length of the physical periodic ring.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset RingWindow

variable (p : Model) {ι : Type*} [LinearOrder ι] {L n R : ℕ}
  {A : Chain.Space (2*n)} {X : ℤ → Chain.Space (2*n)} {S : Finset ι} {B : ℝ}

def ringExponent (k : ℕ) := -Real.log (seamRate p) / ((k:ℝ)+1)^2

def ringWeight (k : ℕ) (x : ℤ) := Real.exp (-ringExponent p k * |(x:ℝ)|)

def ringPrefactor (R : ℕ) (B : ℝ) (k : ℕ) :=
  cost k * (2 * Real.exp ((2*(R:ℝ)+1) * (-Real.log (seamRate p))) * B^(k+1))

def ringCumulantCost (R : ℕ) (B : ℝ) (k : ℕ) :=
  ringPrefactor p R B k * (∑' x : ℤ, ringWeight p k x)^k

theorem ringExponent_pos (k : ℕ) : 0 < ringExponent p k :=
  div_pos (neg_pos.mpr (Real.log_neg (seamRate_pos p) (seamRate_lt_one p))) (by positivity)

theorem ringWeight_summable (k : ℕ) : Summable (ringWeight p k) :=
  summable_exp_int (ringExponent_pos p k)

theorem ringPrefactor_nonneg (hB : 0 ≤ B) (R k : ℕ) : 0 ≤ ringPrefactor p R B k := by
  have := cost_nonneg k
  unfold ringPrefactor
  positivity

theorem ringCumulantCost_nonneg (hB : 0 ≤ B) (R k : ℕ) : 0 ≤ ringCumulantCost p R B k :=
  mul_nonneg (ringPrefactor_nonneg p hB R k)
    (pow_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) k)

theorem ringWeight_prod (R : ℕ) (f : ι → ℤ) {D : ℕ}
    (hD : ∀ i ∈ S, (f i).natAbs ≤ D) :
    seamRate p ^ (D/(S.card+1) - 2*R) ≤
      Real.exp ((2*(R:ℝ)+1) * (-Real.log (seamRate p))) *
        ∏ i ∈ S, ringWeight p S.card (f i) := by
  have hs : ∑ i ∈ S, |(f i:ℝ)| ≤ ((S.card:ℝ)+1)*D := by
    refine (sum_le_sum fun i hi => show |(f i:ℝ)| ≤ D by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact Nat.cast_le.mpr (hD i hi)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have he := mul_le_mul_of_nonneg_left hs (ringExponent_pos p S.card).le
  have hq : ringExponent p S.card * (((S.card:ℝ)+1)*D) =
      -Real.log (seamRate p) * D / ((S.card:ℝ)+1) := by
    unfold ringExponent
    field_simp
  rw [hq] at he
  refine (gap_exp_le (seamRate_pos p) (seamRate_lt_one p) R D (S.card+1) (by omega)).trans ?_
  unfold ringWeight
  rw [← Real.exp_sum,← mul_sum,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith

theorem ring_ordered_product (hn : 0 < n) (h : RingFamily p R B A X)
    (S : Finset ι) (f : ι → ℤ) (hf : ∀ i, f i ∈ offsets n) :
    ‖ordered (ringExpect p) A (fun i => X (f i)) S‖ ≤
      ringPrefactor p R B S.card * ∏ i ∈ S, ringWeight p S.card (f i) := by
  let D := insert 0 (S.image fun i => (f i).natAbs)
  have hd : D.Nonempty := ⟨0,mem_insert_self ..⟩
  have hm := D.max'_mem hd
  have hw := ringWeight_prod p (S := S) R f (D := D.max' hd)
    (fun i hi => le_max' D _ (mem_insert_of_mem (mem_image_of_mem _ hi)))
  have hB := (norm_nonneg A).trans h.anchor_bound
  have hx : ‖A‖ * ∏ i ∈ S, ‖X (f i)‖ ≤ B^(S.card+1) := by
    rw [pow_succ',← prod_const]
    exact mul_le_mul h.anchor_bound
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h.bound _ (hf i)))
      (prod_nonneg fun _ _ => norm_nonneg _) hB
  have he := ring_ordered_radius p (X := fun i => X (f i)) (x := f) (S := S)
    hn h.anchor (fun i _ => h.support _ (hf i)) hm
  have hpos := seamRate_pos p
  have h' := le_trans (by positivity : 0 ≤ seamRate p ^ (D.max' hd/(S.card+1)-2*R)) hw
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hx
    (by positivity) (by positivity)) (cost_nonneg _)).trans_eq ?_)
  unfold ringPrefactor
  ring

theorem ringExpect_finsetSum {J : Type*} (U : Finset J) (F : J → Chain.Space L) :
    ringExpect p (∑ i ∈ U, F i) = ∑ i ∈ U, ringExpect p (F i) := by
  simp only [ringExpect,Thermal.gibbs,Finset.mul_sum,Matrix.trace_sum,Finset.sum_div]

theorem ring_ordered_sum (hn : 0 < n) (h : RingFamily p R B A X) (S : Finset ι) :
    ‖ordered (ringExpect p) A (fun _ => ∑ x ∈ offsets n, X x) S‖ ≤
      ringCumulantCost p R B S.card := by
  have hu : (offsets n).Nonempty := ⟨0,mem_offsets.mpr (by omega)⟩
  refine (ordered_sum_bound (ringExpect_finsetSum p _) hu
    (ring_ordered_product p hn h S)).trans ?_
  have hB := (norm_nonneg A).trans h.anchor_bound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    ((ringWeight_summable p _).sum_le_tsum (offsets n) (fun _ _ => (Real.exp_pos _).le)) _)
    (ringPrefactor_nonneg p hB _ _)

end Hubbard.Line

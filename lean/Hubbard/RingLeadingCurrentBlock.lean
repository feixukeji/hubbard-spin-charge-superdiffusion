module

public import Hubbard.RingLeadingCurrentOrder

/-!
# The summed current as the first cumulant label

Linearity in the distinguished factor allows a sum of translated currents
to be estimated by placing an additional label at the beginning. The
other labels and their positions are shifted by `Fin.succ` together.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingLeadingCurrent
open Fock CARTrace Cumulant Finset RingMixed

variable {k n R L : ℕ} {B : ℝ} (p : Model)

theorem ordered_first_sum {ι : Type*} (s : Finset ι) (J : ι → Chain.Space L)
    (X : Fin k → Chain.Space L) (t : Finset (Fin k)) :
    ordered (ringExpect p) (∑ x ∈ s, J x) X t = ∑ x ∈ s, ordered (ringExpect p) (J x) X t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [ordered_step,Finset.sum_mul,ringExpect_finsetSum]
    conv_rhs =>
      arg 2
      ext x
      rw [ordered_step]
    rw [sum_sub_distrib,sum_comm (s := s) (t := t.ssubsets)]
    refine congrArg (_ - ·) (sum_congr rfl fun u hu => ?_)
    rw [ih u (mem_ssubsets.mp hu),Finset.sum_mul]

def total [NeZero L] (J : Chain.Space L) := ∑ x : Fin L, ringShift x J

theorem shift_total [NeZero L] (J : Chain.Space L) (x : Fin L) :
    ringShift x (total J) = total J := by
  rw [total,map_sum]
  simp only [← ringShift_add]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y => ringShift y J)

variable [NeZero n] {J : Chain.Space (2*n)} {A : Fin k → Chain.Space (2*n)}

theorem total_placed (J : Chain.Space (2*n)) (A : Fin k → Chain.Space (2*n))
    (f : Fin k → Fin (2*n)) (i : Fin k) :
    ringExpect p (total J * placed A f i) = ringExpect p (total J * A i) := by
  have h := ringShift_expect p (f i) (total J * A i)
  rw [map_mul,shift_total] at h
  exact h

def block (J : Chain.Space (2*n)) (A : Fin k → Chain.Space (2*n))
    (t : Finset (Fin k)) (f : Fin k → Fin (2*n)) :=
  ‖ordered (ringExpect p) (total J) (placed A f) t‖

theorem block_sum (hJ : J ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hJB : ‖J‖ ≤ B)
    (hA : ∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i, ‖A i‖ ≤ B) (t : Finset (Fin k)) :
    ∑ f, block p J A t f ≤ Real.exp (spanGrowth p R B * ((t.card:ℝ)+1)^2) *
      ((2*n:ℕ):ℝ)^(k+1-t.card) := by
  let Y : Fin (k+1) → Chain.Space (2*n) := Fin.cons J A
  have hy (i) : Y i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R} := by
    cases i using Fin.cases with
    | zero => exact hJ
    | succ j => simpa only [Y,Fin.cons_succ] using hA j
  have hyb (i) : ‖Y i‖ ≤ B := by
    cases i using Fin.cases with
    | zero => exact hJB
    | succ j => simpa only [Y,Fin.cons_succ] using hb j
  have ht : (0 : Fin (k+1)) ∉ t.map (Fin.succEmb k) := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i hi
  have h := RingWick.block_sum p hy hyb 0 ht
  rw [card_map,← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Fin (2*n))),
    Fintype.sum_prod_type] at h
  refine le_trans ?_ h
  have he (f : Fin k → Fin (2*n)) :
      block p J A t f ≤ ∑ x : Fin (2*n),
        ‖ordered (ringExpect p) (ringShift x J) (placed A f) t‖ := by
    rw [block,total,ordered_first_sum]
    exact norm_sum_le ..
  refine (sum_le_sum fun f _ => he f).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun f _ => ?_
  let g : Fin (k+1) → Fin (2*n) := Fin.cons x f
  have h₀ : placed Y g 0 = ringShift x J := rfl
  have h₁ (i : Fin k) : placed Y g i.succ = placed A f i := by
    simp only [placed,Y,g,Fin.cons_succ]
  change _ = ‖ordered (ringExpect p) (placed Y g 0) (placed Y g) (t.map (Fin.succEmb k))‖
  rw [h₀,ordered_succ _ _ h₁]

theorem factor_sum (J : Chain.Space (2*n)) (A : Fin k → Chain.Space (2*n))
    (d : Fin k → ℕ) (t : Finset (Fin k)) (b : Bool) :
    (∑ f, block p J A t f * RingLeading.rest p A d (univ \ t) b f) * ((2*n:ℕ):ℝ)^k =
      (∑ f, block p J A t f) * ∑ f, RingLeading.rest p A d (univ \ t) b f := by
  apply independent_sum t (univ \ t) disjoint_sdiff_self_right
  · intro f g h
    have ht (i) (hi : i ∈ t) : placed A f i = placed A g i := by rw [placed,placed,h i hi]
    rw [block,block,ordered_congr _ _ ht]
  · intro f g h
    have hv (i) (hi : i ∈ univ \ t) : placed A f i = placed A g i := by rw [placed,placed,h i hi]
    rw [RingLeading.rest,RingLeading.rest,RingLeading.residual_congr _ _ _ hv]

end Hubbard.Line.RingLeadingCurrent

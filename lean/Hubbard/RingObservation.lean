module

public import Hubbard.RingLeadingCurrent
public import Hubbard.RingLetters

/-!
# Position sums for the two static observables

`insertCurrent` selects the ordinary expectation or the expectation with
the total spin current on the left. The one-letter current terms vanish
by site reflection before any restriction on the letter positions.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingMarked
open Fock CARTrace RingWindow RingMixed Finset Real

variable {n k : ℕ} [NeZero n] {p : Model} {B : ℝ}

def insertCurrent (b : Bool) (n : ℕ) : Chain.Space (2*n) :=
  if b then total .spin n else 1

def observe (p : Model) (b : Bool) (X : Chain.Space (2*n)) :=
  ringExpect p (insertCurrent b n * X)

omit [NeZero n] in
theorem observe_add (p : Model) (b : Bool) (X Y : Chain.Space (2*n)) :
    observe p b (X+Y) = observe p b X + observe p b Y := by
  simp only [observe,ringExpect,Thermal.gibbs,mul_add,Matrix.trace_add,add_div]

omit [NeZero n] in
theorem observe_smul (p : Model) (b : Bool) (c : ℂ) (X : Chain.Space (2*n)) :
    observe p b (c • X) = c * observe p b X := by
  rw [observe,mul_smul_comm,expect_smul,observe]

omit [NeZero n] in
theorem observe_sum (p : Model) (b : Bool) {ι : Type*} (s : Finset ι)
    (F : ι → Chain.Space (2*n)) :
    observe p b (∑ i ∈ s, F i) = ∑ i ∈ s, observe p b (F i) := by
  simp only [observe,mul_sum,ringExpect_finsetSum]

theorem observe_shift (p : Model) (b : Bool) (x : Fin (2*n)) (X : Chain.Space (2*n)) :
    observe p b (ringShift x X) = observe p b X := by
  rw [observe,observe,← ringShift_expect p x (insertCurrent b n * X),map_mul]
  cases b <;> simp [insertCurrent,shift_total]

theorem Letter.current {X : Chain.Space (2*n)} {m : Bool} {d : ℕ}
    (h : Letter p B m d X) (hd : d = 1) :
    ringExpect p (total .spin n * X) = 0 := by
  obtain ⟨x,hx⟩ := h.2.2.2.2.2 hd
  have he := RingReflection.expect_eq x p ((RingReflection.match_total x).mul hx)
  rw [neg_mul] at he
  simp only [ringExpect,Thermal.gibbs,mul_neg,Matrix.trace_neg,neg_div] at he
  exact neg_eq_self.mp he.symm

theorem bond_local (hn : 2 ≤ n) :
    RingWindow.bond .spin n 0 ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box 6} := by
  have h (x : ℤ) (hx : x.natAbs ≤ 1) : place n x ∈
      {i | pos (addSite (2*n) i) ∈ box 6} := by
    change pos (addSite (2*n) (place n x)) ∈ box 6
    rw [place_pos (mem_offsets.mpr (by omega)),mem_box]
    omega
  exact current_even (h 0 (by decide)) (h (0+1) (by decide)) .spin

theorem bond_total (n : ℕ) [NeZero n] :
    RingLeadingCurrent.total (RingWindow.bond .spin n 0) = total .spin n := by
  rw [RingLeadingCurrent.total,total_eq]
  exact (translates_sum (fun x _ => bond_translate .spin x)).symm

def mainTerm (p : Model) (b : Bool) (A : Fin k → Chain.Space (2*n)) (q : Fin k → ℕ)
    (f : Fin k → Fin (2*n)) : ℂ :=
  if b then LeadingCurrent (ringExpect p) (total .spin n) (placed A f) q
  else Leading (ringExpect p) (placed A f) q univ

def obsCost (p : Model) (B : ℝ) (d : ℕ) := exp ((spanGrowth p 6 B+1) * ((d:ℝ)+1)^2)

theorem obsCost_pos (p : Model) (B : ℝ) (d : ℕ) : 0 < obsCost p B d := exp_pos _

theorem obsCost_mono (p : Model) (hB : 0 ≤ B) : Monotone (obsCost p B) := by
  intro a b h
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _) _) (by have := spanGrowth_pos p hB 6; positivity)

theorem sum_observe (b cut : Bool) (hn : 2 ≤ n) (hB : 2 ≤ B)
    {A : Fin k → Chain.Space (2*n)} {q : Fin k → ℕ} {t : Fin k → Bool}
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) :
    ∑ f, ‖observe p b (word A f) - (if cut then mainTerm p b A q f else 0)‖ ≤
      obsCost p B k * ((2*n:ℕ):ℝ)^(((∑ i, q i) - if cut then 1 else 0)/2) := by
  have h₀ : 0 ≤ B := by linarith
  have hd (i) : 0 < q i := (ha i).2.2.1
  have hz (i) (hi : q i = 1) := (ha i).2.2.2.2.1 (.inl hi)
  have hw (f) : word A f = Cumulant.word (placed A f) univ := by
    simp only [word,Cumulant.word,Fin.sort_univ,List.ofFn_eq_map]
    rfl
  cases b with
  | true =>
    have h := RingLeadingCurrent.sum_estimate p (bond_local hn)
      ((norm_ringCurrent .spin _ _).trans hB) (fun i => (ha i).1) (fun i => (ha i).2.1) q hd hz
      (by rw [bond_total,RingReflection.total_expect_zero p (NeZero.pos n)])
      (fun i hi => by rw [bond_total,(ha i).current hi]) cut
    simpa only [observe,insertCurrent,ite_true,hw,mainTerm,bond_total,obsCost] using h
  | false =>
    have h := RingLeading.sum_subset p h₀ q univ (fun i _ => (ha i).1)
      (fun i _ => (ha i).2.1) (fun i _ => hd i) (fun i _ => hz i) cut
    simp only [card_univ,Fintype.card_fin,Nat.sub_self,zero_add] at h
    simp only [observe,insertCurrent,Bool.false_eq_true,ite_false,one_mul,hw,mainTerm]
    refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right zero_le_one) _) (by have := spanGrowth_pos p h₀ 6; positivity)

end Hubbard.Line.RingMarked

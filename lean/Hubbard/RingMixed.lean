module

public import Hubbard.RingMixedCut
public import Hubbard.RingMomentGrowth

/-!
# Mixed moments of translated local matrices on the even Hubbard ring

The order of the factors is fixed, but each factor has its own matrix,
translation, and centring requirement. Absolute values are taken before
the positional sum. Odd local matrices are allowed.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line
open Finset Cumulant Real

namespace RingMixed
variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model) (u : Fin k → Bool)
  {A : Fin k → Chain.Space (2*n)}

theorem graded_sum (hB : 0 ≤ B) (hA : ∀ i, A i ∈ evenSupp n (box R : Set ℤ))
    (hb : ∀ i, ‖A i‖ ≤ B) (hz : ∀ i, u i = false → ringExpect p (A i) = 0)
    (hg : ∀ i, Graded (A i)) :
    ∑ f, moment p A univ f ≤
      exp ((spanGrowth p R B + 2) * (k:ℝ)^2) * ((2*n:ℕ):ℝ)^(degree u univ) := by
  have hL : 1 ≤ 2*n := by have := NeZero.pos n; omega
  have hstep (s : Finset (Fin k)) (hs : s.Nonempty) :
      ∑ f, moment p A s f ≤ exp (spanGrowth p R B * (s.card:ℝ)^2) * ((2*n:ℕ):ℝ)^(degree u s)
        + ∑ t ∈ cuts s, ∑ f, moment p A t f * moment p A (s \ t) f := by
    obtain ⟨a,ha⟩ := hs
    by_cases h : 2 ≤ s.card ∨ u a = true
    · have he := sum_le_sum (s := univ) fun f _ => moment_split p hA hg hb hB ha f
      rw [sum_add_distrib,sum_comm (s := univ) (t := cuts s)] at he
      refine he.trans (add_le_add_left ((sum_error p hB R s a).trans ?_) _)
      have hc := ringCumulantCost_exp p hB R (s.erase a).card
      rw [← Nat.cast_succ,Nat.succ_eq_add_one,card_erase_add_one ha] at hc
      exact mul_le_mul hc (pow_le_pow_right₀ (by exact_mod_cast hL) (degree_erase u ha h))
        (by positivity) (exp_pos _).le
    · have hs : 0 < s.card := card_pos.mpr ⟨a,ha⟩
      obtain ⟨i,hi⟩ := card_eq_one.mp (show s.card = 1 by omega)
      have hai : a = i := mem_singleton.mp (hi ▸ ha)
      have hua : u a = false := Bool.eq_false_iff.mpr (fun h' => h (.inr h'))
      have hs' : s = {a} := hi.trans (by rw [hai])
      have hzero (f : Fin k → Fin (2*n)) : moment p A s f = 0 := by
        simp [moment,word,hs',placed,ringShift_expect,hz a hua]
      simp only [hzero,sum_const_zero]
      exact add_nonneg (by positivity) (sum_nonneg fun t _ =>
        sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hloc (s : Finset (Fin k)) (f g : Fin k → Fin (2*n)) (h : ∀ i ∈ s, f i = g i) :
      moment p A s f = moment p A s g := by
    have hw : word (placed A f) s = word (placed A g) s :=
      word_congr fun i hi => by rw [placed,placed,h i hi]
    rw [moment,moment,hw]
  simpa only [card_univ,Fintype.card_fin] using
    sum_bound u (moment p A) hL (spanGrowth_pos p hB R).le
      (fun _ _ => norm_nonneg _) (fun _ => by simp [moment,ringExpect_unit]) hloc hstep univ

/-- Split the factors indexed by `s` into their two parity components.
Each component retains the original support, norm bound, and any prescribed
zero expectation. -/
theorem partial_sum (hB : 0 ≤ B) (s : Finset (Fin k))
    (hA : ∀ i, A i ∈ evenSupp n (box R : Set ℤ))
    (hb : ∀ i, ‖A i‖ ≤ B) (hz : ∀ i, u i = false → ringExpect p (A i) = 0)
    (hg : ∀ i, i ∉ s → Graded (A i)) :
    ∑ f, moment p A univ f ≤
      2^s.card * (exp ((spanGrowth p R B + 2) * (k:ℝ)^2) * ((2*n:ℕ):ℝ)^(degree u univ)) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact graded_sum p u hB hA hb hz (fun i => hg i (notMem_empty i))
  | @insert i s hi ih =>
    let Z := fun b : Bool => Function.update A i (part b (A i))
    have hZ (b : Bool) :
        ∑ f, moment p (Z b) univ f ≤
          2^s.card * (exp ((spanGrowth p R B + 2) * (k:ℝ)^2) * ((2*n:ℕ):ℝ)^(degree u univ)) := by
      apply ih
      · intro j
        by_cases h : j = i
        · subst j
          simpa only [Z,Function.update_self,evenSupp] using part_mem (hA i) b
        · simpa only [Z,Function.update_of_ne h] using hA j
      · intro j
        by_cases h : j = i
        · subst j
          simpa only [Z,Function.update_self] using (norm_part b (A i)).trans (hb i)
        · simpa only [Z,Function.update_of_ne h] using hb j
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa only [Z,Function.update_self] using part_centered (hz i hj) b
        · simpa only [Z,Function.update_of_ne h] using hz j hj
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa only [Z,Function.update_self] using part_graded b (A i)
        · simpa only [Z,Function.update_of_ne h] using hg j (by simp [h,hj])
    have hs (f : Fin k → Fin (2*n)) : moment p A univ f ≤ ∑ b, moment p (Z b) univ f := by
      have he : word (placed A f) univ = ∑ b, word (placed (Z b) f) univ := by
        apply word_expand (F := fun b => placed (Z b) f) (mem_univ i)
        · simp only [placed,Z,Function.update_self,← map_sum,parts_sum]
        · intro b _ j h
          simp only [placed,Z,Function.update_of_ne h]
      rw [moment,he,ringExpect_finsetSum]
      exact norm_sum_le _ _
    refine (sum_le_sum fun f _ => hs f).trans ?_
    rw [sum_comm,Fintype.sum_bool,card_insert_of_notMem hi,pow_succ',mul_assoc,
      two_mul ((2:ℝ)^s.card * _)]
    exact add_le_add (hZ true) (hZ false)

theorem exp_bound {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    2^k * exp ((c+2) * (k:ℝ)^2) ≤ exp ((c+3) * ((k:ℝ)+1)^2) := by
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₂ k)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) k)]

end RingMixed

open RingMixed in
/-- The absolute sum of all translated ordered mixed moments. A `false`
label requires centring; a `true` label is unrestricted. The quotient by
two in the volume exponent is natural-number division. -/
theorem ring_mixed_moment_sum (p : Model) (R : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (k : ℕ) (A : Fin k → Chain.Space (2*n)),
        (∀ i, A i ∈ evenSupp n (box R : Set ℤ)) → (∀ i, ‖A i‖ ≤ B) →
        ∀ u : Fin k → Bool, (∀ i, u i = false → ringExpect p (A i) = 0) →
          ∑ f : Fin k → Fin (2*n),
            ‖ringExpect p (List.ofFn fun i => ringShift (f i) (A i)).prod‖ ≤
          Real.exp (C * ((k:ℝ)+1)^2) * ((2*n:ℕ):ℝ)^
            ((univ.filter fun i => !u i).card / 2 + (univ.filter fun i => u i).card) := by
  have hb := zero_le_one.trans hB
  have hc := spanGrowth_pos p hb R
  refine ⟨spanGrowth p R B + 3,by positivity,?_⟩
  intro n hn
  let hn' : NeZero n := ⟨by omega⟩
  intro k A hA hnorm u hz
  have h := partial_sum p u hb univ hA hnorm hz (fun i hi => (hi (mem_univ i)).elim)
  rw [degree_univ,card_univ,Fintype.card_fin,← mul_assoc] at h
  simp only [moment,word,Fin.sort_univ] at h
  simp only [List.ofFn_eq_map]
  exact h.trans (mul_le_mul_of_nonneg_right (exp_bound hc.le k) (by positivity))

end Hubbard.Line

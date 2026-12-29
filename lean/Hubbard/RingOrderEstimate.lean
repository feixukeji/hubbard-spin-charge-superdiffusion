module

public import Hubbard.RingPairWeight
public import Hubbard.RingObservationBound

/-! # Error in replacing ordered ring sums by block times -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMarked

variable {k n P : ℕ} [NeZero n] (p : Model) {row width q : Fin k → ℕ}
  {A : Fin k → Chain.Space (2*n)} {B : ℝ} {t : Fin k → Bool}

def labelError (p : Model) (B : ℝ) (P : ℕ) :=
  ((P:ℝ)+1) * (2 * (P:ℝ) * (P+2)) * (7 * blockCost p B)^P

theorem tags_le (P : ℕ) (b : Bool) : (tags P b).card ≤ P+1 := by
  cases b
  · simp [tags]
  · rw [tags,ite_eq_left rfl,card_image_of_injective _ (Option.some_injective _),
      card_univ,Fintype.card_fin]; omega

theorem assignment_error (hn : 6 ≤ n) (hB : 2 ≤ B) (hp : 1 ≤ P) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i))
    {g : Fin k → Fin P} (hg : g ∈ RingAssignment.good q P)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖(∑ f, mask row width f * evaluate b (atPositions p A f) g) -
      ((2*n:ℕ):ℂ)^P / P.factorial * (orders row g * evaluate b (weight p row A) g)‖ ≤
      labelError p B P * ((2*n:ℕ):ℝ)^(P-1) := by
  have hq (i) : 0 < q i := (ha i).2.2.1
  simp only [evaluate,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  let R := 2 * (P:ℝ) * (P+2) * ((2*n:ℕ):ℝ)^(P-1) * (7 * blockCost p B)^P
  have hc := blockCost_pos p hB
  have htag (a : Option (Fin P)) (_ : a ∈ tags P b) :
      ‖(∑ f, mask row width f * ∏ j, atPositions p A f (flag a j) (group g j)) -
        ((2*n:ℕ):ℂ)^P / P.factorial * (orders row g *
          ∏ j, weight p row A (flag a j) (group g j))‖ ≤ R := by
    have h := block_error p (flag a) hn hB hp ha (g := g) (RingAssignment.mem_good.mp hg)
      row width h₁ hw
    simp_rw [mass_eq p row A hq hg] at h
    rw [← mul_assoc,mul_comm (_ / _ * _)]
    exact h
  refine (norm_sum_le ..).trans ((sum_le_sum htag).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have he : ((tags P b).card:ℝ) ≤ P+1 := by exact_mod_cast tags_le P b
  exact (mul_le_mul_of_nonneg_right he (by unfold R; positivity : 0 ≤ R)).trans_eq
    (by unfold R labelError; ring)

def assignmentSum (p : Model) (row q : Fin k → ℕ) (A : Fin k → Chain.Space (2*n))
    (P : ℕ) (b : Bool) : ℂ :=
  ∑ g ∈ RingAssignment.good q P, orders row g * evaluate b (weight p row A) g

theorem all_assignments (hn : 6 ≤ n) (hB : 2 ≤ B) (hp : 1 ≤ P) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hd : ∑ i, q i = 2*P)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖(P.factorial:ℂ) * (∑ f, mask row width f * mainTerm p b A q f) -
      ((2*n:ℕ):ℂ)^P / P.factorial * assignmentSum p row q A P b‖ ≤
      (P:ℝ)^k * labelError p B P * ((2*n:ℕ):ℝ)^(P-1) := by
  have hq (i) : 0 < q i := (ha i).2.2.1
  rw [assignmentSum,mul_sum,mul_sum]
  simp_rw [mul_left_comm (P.factorial:ℂ) (mask row width _),evaluate_main p A b hq hd,
    mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum fun g hg =>
    assignment_error p hn hB hp b ha hg h₁ hw).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  have hc : (RingAssignment.good q P).card ≤ P^k := by
    simpa [Fintype.card_fun] using card_le_univ (RingAssignment.good q P)
  have hb := blockCost_pos p hB
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold labelError; positivity)

theorem scale_even (n P : ℕ) [NeZero n] :
    scale n (2*P) = (((2*n:ℕ):ℂ)^P)⁻¹ := by
  rw [scale,pow_mul,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_inv,Complex.ofReal_natCast,inv_pow]

theorem normalized_assignments (hn : 6 ≤ n) (hB : 2 ≤ B) (hp : 1 ≤ P) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hd : ∑ i, q i = 2*P)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖modelSum p b A q (mask row width) -
      assignmentSum p row q A P b / (P.factorial:ℂ)^2‖ ≤
      (P:ℝ)^k * labelError p B P / ((2*n:ℕ):ℝ) := by
  have h := all_assignments (row := row) p hn hB hp b ha hd h₁ hw
  let L : ℝ := ((2*n:ℕ):ℝ)
  have hL : 0 < L := by unfold L; positivity
  have hnz : ((2*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (2*n))
  have hf : (P.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf' : 1 ≤ (P.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos P
  let x := modelSum p b A q (mask row width) -
      assignmentSum p row q A P b / (P.factorial:ℂ)^2
  have he : ((2*n:ℕ):ℂ)^P * ((P.factorial:ℂ) * x) =
      (P.factorial:ℂ) * (∑ f, mask row width f * mainTerm p b A q f) -
        ((2*n:ℕ):ℂ)^P / P.factorial * assignmentSum p row q A P b := by
    unfold x
    rw [modelSum,hd,scale_even]
    field_simp
  rw [← he,norm_mul,norm_pow,Complex.norm_natCast,norm_mul,Complex.norm_natCast] at h
  change ‖x‖ ≤ _ / L
  rw [le_div_iff₀ hL]
  apply le_of_mul_le_mul_right _ (pow_pos hL (P-1))
  refine le_trans ?_ h
  rw [mul_assoc,mul_comm L,← pow_succ,Nat.sub_add_cancel hp,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hf') (by positivity)

end Hubbard.Line.RingPlace

module

public import Hubbard.RingObservation
public import Hubbard.RingExpansionBoundAlgebra

/-!
# Uniform bounds and the leading approximation for normalized words

The normalized full moment is bounded independently of the length. When
the leading terms are removed one half power of the length is saved.
Both statements apply to the sum with the total current as well.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMarked
open Finset Real
variable {n k D : ℕ} [NeZero n] {p : Model} {B : ℝ}

private theorem scale_estimate (n d j : ℕ) [NeZero n] (h : 2*j ≤ d) :
    ‖scale n d‖ * ((2*n:ℕ):ℝ)^j ≤ 1 := by
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by
    have := NeZero.pos n
    exact_mod_cast (by omega : 1 ≤ 2*n)
  have hs : 1 ≤ √((2*n:ℕ):ℝ) := Real.one_le_sqrt.mpr hL
  simp only [scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sqrt_nonneg _)]
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  apply le_trans _ (pow_le_pow_right₀ hs h)
  rw [pow_mul,Real.sq_sqrt (zero_le_one.trans hL)]

private theorem scale_gain (n d j : ℕ) [NeZero n] (h : 2*j+1 ≤ d) :
    ‖scale n d‖ * ((2*n:ℕ):ℝ)^j ≤ ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  have he : d = 1+(d-1) := by omega
  have hl := scale_estimate n (d-1) j (by omega)
  calc
    _ = ‖scale n 1‖ * (‖scale n (d-1)‖ * ((2*n:ℕ):ℝ)^j) := by
      rw [← mul_assoc,← norm_mul,← scale_add,← he]
    _ ≤ ‖scale n 1‖ := mul_le_of_le_one_right (norm_nonneg _) hl
    _ = _ := by
      rw [scale,pow_one,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sqrt_nonneg _),
        Real.sqrt_eq_rpow,neg_div,Real.rpow_neg (by positivity)]

def modelSum (p : Model) (b : Bool) (A : Fin k → Chain.Space (2*n)) (q : Fin k → ℕ)
    (w : (Fin k → Fin (2*n)) → ℂ) :=
  scale n (∑ i, q i) * ∑ f, w f * mainTerm p b A q f

private theorem scale_observe (b cut : Bool) (hn : 2 ≤ n) (hB : 2 ≤ B)
    {A : Fin k → Chain.Space (2*n)} {q : Fin k → ℕ} {t : Fin k → Bool}
    (ha : ∀ i, Letter p B (t i) (q i) (A i))
    {w : (Fin k → Fin (2*n)) → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖observe p b (scale n (∑ i, q i) • weighted A w) -
      (if cut then modelSum p b A q w else 0)‖ ≤
      obsCost p B k * (‖scale n (∑ i, q i)‖ *
        ((2*n:ℕ):ℝ)^(((∑ i, q i) - if cut then 1 else 0)/2)) := by
  let e := fun f => observe p b (word A f) - if cut then mainTerm p b A q f else 0
  have h : observe p b (scale n (∑ i, q i) • weighted A w) -
      (if cut then modelSum p b A q w else 0) =
      scale n (∑ i, q i) * ∑ f, w f * e f := by
    cases cut <;> simp only [weighted,observe_smul,observe_sum,e,modelSum,ite_true,
      Bool.false_eq_true,ite_false,sub_zero,mul_sub,sum_sub_distrib]
  rw [h,norm_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (sum_le_sum fun f _ => ?_).trans (sum_observe b cut hn hB ha)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw f)

theorem word_approx (b : Bool) (hn : 2 ≤ n) (hB : 2 ≤ B)
    {A : Fin k → Chain.Space (2*n)} {q : Fin k → ℕ} {t : Fin k → Bool}
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hq : 0 < ∑ i, q i)
    {w : (Fin k → Fin (2*n)) → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖observe p b (scale n (∑ i, q i) • weighted A w) - modelSum p b A q w‖ ≤
      obsCost p B k * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  have h := scale_observe b true hn hB ha hw
  simp only [ite_true] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scale_gain _ _ _ (by omega)) (obsCost_pos ..).le)

theorem word_bound (b : Bool) (hn : 2 ≤ n) (hB : 2 ≤ B)
    {A : Fin k → Chain.Space (2*n)} {q : Fin k → ℕ} {t : Fin k → Bool}
    (ha : ∀ i, Letter p B (t i) (q i) (A i))
    {w : (Fin k → Fin (2*n)) → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖observe p b (scale n (∑ i, q i) • weighted A w)‖ ≤ obsCost p B k := by
  have h := scale_observe b false hn hB ha hw
  simp only [Bool.false_eq_true,ite_false,sub_zero,Nat.sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (obsCost_pos ..).le (scale_estimate _ _ _ (by omega)))

theorem Expansion.observe_le (b : Bool) (hn : 2 ≤ n) (hB : 2 ≤ B)
    {ι : Type} {F : ι → Chain.Space (2*n)} {m : Bool} {c : ℝ}
    (h : Expansion p B m D c F) (x : ι) :
    ‖observe p b (F x)‖ ≤ c * obsCost p B D := by
  have hm := obsCost_mono p (show 0 ≤ B by linarith)
  induction h with
  | zero => simp [observe,ringExpect,Thermal.gibbs]
  | add _ _ ih ig =>
    rw [observe_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih ig)
  | mono h hd hc ih =>
    exact ih.trans (mul_le_mul hc (hm hd) (obsCost_pos ..).le (h.nonneg.trans hc))
  | @atom d k A q t w ha hd _ hw =>
    rw [one_mul]
    have hq : k ≤ ∑ i, q i := by
      simpa using (sum_le_sum (s := univ) (f := fun _ => 1) (g := q)
        fun i _ => (ha i).2.2.1)
    exact (word_bound b hn hB ha (hw x)).trans (hm (hq.trans hd))

end Hubbard.Line.RingMarked

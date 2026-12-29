module

public import Hubbard.TracePolyBound
public import Hubbard.RingTestAllTime

/-! # Combining the dyadic trace polynomials with a uniform cost -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Hubbard.TraceBudget
open TraceBrownian TraceSystem Line.RingTest
open Finset (range univ)

def dyad (j i : ℕ) : ℝ := 2^(j+i)
def tests (j k : ℕ) := sum (range k) fun i => approximant (dyad j i)
def budget (j k : ℕ) := k + ∑ i ∈ range k, degree (dyad j i)

theorem dyad_ge {j : ℕ} (hj : 1 ≤ j) (i : ℕ) : 2 ≤ dyad j i := by
  simpa only [pow_one,dyad] using
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+i by omega)

theorem radius_le {j k i : ℕ} (hi : i ∈ range k) : dyad j i ≤ maxRadius j k :=
  pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (Finset.mem_range.mp hi).le j)

theorem budget_term {k i : ℕ} (j : ℕ) (hi : i ∈ range k) :
    degree (dyad j i) + k ≤ budget j k := by
  rw [budget,add_comm]
  exact Nat.add_le_add_left (Finset.single_le_sum (f := fun n => degree (dyad j n))
    (fun _ _ => Nat.zero_le _) hi) _

theorem valid_tests (j k : ℕ) : Valid (budget j k) (tests j k) :=
  Valid.sum _ _ fun i hi => (valid_approximant (dyad j i)).mono
    ((Nat.le_add_right ..).trans (budget_term j hi))

theorem mass_tests {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    mass (tests j k) ≤ Real.exp ((budget j k : ℝ)^2) := by
  rw [tests,mass_sum]
  have hd : (budget j k:ℝ) ≤ (budget j k:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (budget j k)
  refine (Finset.sum_le_sum (g := fun _ => Real.exp ((budget j k:ℝ)-k)) ?_).trans ?_
  · intro i hi
    refine (mass_approximant (le_trans (by norm_num) (dyad_ge hj i))).trans
      (Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr ?_))
    exact_mod_cast budget_term j hi
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ Real.exp k by linarith [Real.add_one_le_exp k])
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem budget_bound {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (budget j k:ℝ) ≤ Real.exp ((costRate+2) * maxRadius j k^2) := by
  have h1 : 1 ≤ maxRadius j k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hk : (k:ℝ) ≤ maxRadius j k^2 := by
    refine le_trans ?_ (le_self_pow₀ h1 (by decide : 2 ≠ 0))
    have h : k ≤ 2^(j+k) := (show k ≤ j+k by omega).trans (Nat.lt_two_pow_self).le
    unfold maxRadius
    exact_mod_cast h
  let L := costRate * maxRadius j k^2
  have hl : 0 ≤ L := mul_nonneg costRate_pos.le (sq_nonneg _)
  have ht (i) (hi : i ∈ range k) : (degree (dyad j i) : ℝ) ≤ Real.exp L :=
    (degree_le (le_trans (by norm_num) (dyad_ge hj i))).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold dyad; positivity)
        (radius_le hi) _) costRate_pos.le))
  rw [budget,Nat.cast_add,Nat.cast_sum]
  refine (add_le_add le_rfl (Finset.sum_le_sum ht)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_mul,Real.exp_add]
  have h2 : 2*(k:ℝ) ≤ Real.exp (2 * maxRadius j k^2) := by
    linarith [Real.add_one_le_exp (2 * maxRadius j k^2)]
  change _ ≤ Real.exp L * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos L).le)
  linarith [mul_le_mul_of_nonneg_left (Real.one_le_exp hl) (Nat.cast_nonneg (α := ℝ) k)]

theorem single_admissible {r : ℝ} (hr : 1 ≤ r) :
    RingSeries.admissible (degree r) univ (z (approximant r)) (q (approximant r)) :=
  (valid_approximant r).admissible ((mass_approximant hr).trans (Real.exp_le_exp.mpr
    (le_self_pow₀ (Nat.one_le_cast.mpr (degree_pos r)) (by decide))))

theorem eval_tests (j k : ℕ) :
    ∀ᵐ ω ∂prob, ∀ ξ, eval (tests j k) ξ ω =
      ∑ i ∈ range k, eval (approximant (dyad j i)) ξ ω := by
  filter_upwards [ae_all_poly_eq_val] with ω h
  intro ξ
  rw [eval,h,tests,val_sum]
  exact Finset.sum_congr rfl fun _ _ => (h _ _).symm

theorem slope_tests {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    slope (tests j k) =ᵐ[prob] ∑ i ∈ range k, slope (approximant (dyad j i)) := by
  have hd (i : ℕ) := (polyC_poly
    (single_admissible (show 1 ≤ dyad j i from le_trans (by norm_num) (dyad_ge hj i)))).deriv 0
  filter_upwards [eval_tests j k,ae_all_iff.mpr hd] with ω h hω
  change deriv (fun ξ => eval (tests j k) ξ ω) 0 = _
  rw [funext h,Finset.sum_apply]
  refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hω i)).differentiableAt.hasDerivAt

/-- A fixed index type lets the choice of the moment constant precede all
degree and term-count choices. -/
def index (P : Terms) := (univ : Finset (Fin P.length)).map Fin.valEmbedding
def coeffAt (P : Terms) (i : ℕ) : ℝ := if hi : i < P.length then z P ⟨i,hi⟩ else 0
def wordAt (P : Terms) (i : ℕ) : List ℕ := if hi : i < P.length then q P ⟨i,hi⟩ else []

theorem admissible_index {d : ℕ} {P : Terms} (ha : RingSeries.admissible d univ (z P) (q P)) :
    RingSeries.admissible d (index P) (coeffAt P) (wordAt P) := by
  constructor
  · intro i hi
    obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hi
    simpa [wordAt] using ha.1 a ha'
  · rw [index,Finset.sum_map]
    simpa [coeffAt] using ha.2

theorem poly_index (P : Terms) : TraceSystem.poly (index P) (coeffAt P) (wordAt P) = eval P := by
  funext ξ ω
  simp only [poly,polyC,eval,index,Finset.sum_map]
  simp [coeffAt,wordAt]

theorem slope_index (P : Terms) :
    driftValue (index P) (coeffAt P) (wordAt P) = slope P := by
  funext ω
  rw [driftValue,poly_index]
  rfl

end Hubbard.TraceBudget

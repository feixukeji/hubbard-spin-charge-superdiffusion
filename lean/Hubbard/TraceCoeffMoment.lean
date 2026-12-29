module

public import Hubbard.TraceMoment
public import Hubbard.TraceReality
public import Hubbard.TraceCounterNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Even moments and Lᵖ bounds for the Brownian Taylor coefficients

Reality turns the even absolute moment into the moment of repeated
trace slots. The total requested degree is `2*q*m`, so only the term
of order `q*m` in the matrix exponential contributes. Keeping its
factorial gives a bound at every positive radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate ENNReal Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open RingSeries TraceBrownian TraceReplica

/-- The grading uses the support of the drift and noise matrices and
holds for every real drift parameter. -/
theorem gen_drives_raises (K : ℕ) (s : Slots) (ξ : ℝ) :
    Raises 2 (gen (drives K s ξ) (fields K s)) := by
  have hd (i : Fin s.length) : Raises 2 (TraceTensor.single i (drives K s ξ i)) := by
    apply Raises.single
    intro x y h
    simp [drives,D,h]
  have hv (i : Fin s.length) (a : Fin 3) : Raises 1 (TraceTensor.single i (fields K s i a)) := by
    apply Raises.single
    intro x y h
    simp [fields,noise,h]
  unfold gen
  refine Raises.add (Raises.sum fun i _ => hd i)
    (Raises.sum fun i _ => Raises.sum fun j _ => Raises.sum fun a _ => ?_)
  exact (hv i a).mul (hv j a)

theorem norm_targetMoment_le (K : ℕ) (s : Slots) (ξ : ℝ) (hξ : |ξ| ≤ 1) (P : ℕ)
    (hd : ∀ x : Fin s.length → Fin 2, level (finalIndex K s x) = 2*P) :
    ‖targetMoment K s ξ‖ ≤
      (2:ℝ)^s.length * ((3/2:ℝ) * ((s.length:ℝ)+1)^2)^P / (P.factorial:ℝ) := by
  rw [targetMoment]
  calc
    _ ≤ ∑ _x ∈ starts s, ((3/2:ℝ) * ((s.length:ℝ)+1)^2)^P / (P.factorial:ℝ) := by
      refine (norm_sum_le ..).trans (sum_le_sum fun x _ => ?_)
      rw [(gen_drives_raises K s ξ).exponential _ _ P (by rw [initial_level,zero_add,hd]),
        norm_div,Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (TraceTensor.norm_entry_le _ _ _).trans ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_gen_drives_le K s ξ hξ) _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast starts_le s) (by positivity)

variable (q m : ℕ) (ξ : ℝ)

theorem memLp_X : MemLp (X q ξ) (↑(2*m) : ℝ≥0∞) prob := by
  exact memLp_finsetSum univ (f := fun (i : Fin 2) ω => coeff q false ξ ω q i i)
    fun i _ => memLp_solution_even (D q false ξ) (noise q false) (0,i) (readLevel q q i) m

theorem integrable_norm_X_pow : Integrable (fun ω => ‖X q ξ ω‖^(2*m)) prob :=
  (memLp_X q m ξ).integrable_norm_pow'

theorem moment_replicate_ae :
    moment (List.replicate (2*m) q) 0 ξ =ᵐ[prob]
      (fun ω => ((‖X q ξ ω‖^(2*m) : ℝ) : ℂ)) := by
  filter_upwards [X_real q ξ] with ω hω
  change conj (X q ξ ω) = X q ξ ω at hω
  simp only [moment,pow_zero,one_mul,List.map_replicate,List.prod_replicate]
  rw [pow_mul,pow_mul,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hω,sq]

/-- The `2*m`-th absolute moment retains the factorial of the unique
contributing order of the tensor generator. -/
theorem integral_norm_X_pow_le (hm : 1 ≤ m) (hξ : |ξ| ≤ 1) :
    (∫ ω, ‖X q ξ ω‖^(2*m) ∂prob) ≤
      (2:ℝ)^(2*m) * ((3/2:ℝ) * (↑(2*m : ℕ)+1:ℝ)^2)^(q*m) / ((q*m).factorial:ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp [X_zero]
  let l := List.replicate (2*m) q
  have he : 0 + l.sum = 2 * (q*m) := by
    unfold l
    rw [zero_add,List.sum_replicate,smul_eq_mul]
    ring
  have hd : 0 < 0 + l.sum := by rw [he]; positivity
  have hs (k : ℕ) (hk : k ∈ l) : k ≤ 0 + l.sum :=
    (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (Nat.le_add_left ..)
  have hl (x : Fin (slots l 0).length → Fin 2) :
      level (finalIndex (0+l.sum) (slots l 0) x) = 2 * (q*m) :=
    (end_level_slots hd l 0 x hs).trans he
  have hb := norm_targetMoment_le (0+l.sum) (slots l 0) ξ hξ (q*m) hl
  rw [show (slots l 0).length = 2*m by simp [slots,l]] at hb
  have hn : 0 ≤ ∫ ω, ‖X q ξ ω‖^(2*m) ∂prob :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← integral_complex_ofReal,
    integral_congr_ae (moment_replicate_ae q m ξ).symm,integral_moment ξ l 0 hd]
  exact hb

private theorem factorial_bound (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) :
    (2:ℝ)^(2*m) * ((3/2:ℝ) * (↑(2*m : ℕ)+1:ℝ)^2)^(q*m) / ((q*m).factorial:ℝ) ≤
      (2 * Real.exp (10 * (m:ℝ) * R^2) / R^q)^(2*m) := by
  let B := (3/2:ℝ) * (↑(2*m : ℕ)+1:ℝ)^2
  have hb : B ≤ (↑(2*m : ℕ) : ℝ) * (10 * (m:ℝ)) := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold B
    push_cast
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  have he : Real.exp (B * R^2) ≤ Real.exp (10 * (m:ℝ) * R^2)^(2*m) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hp : (R^q)^(2*m) = (R^2)^(q*m) := by
    rw [← pow_mul,← pow_mul,show q * (2*m) = 2 * (q*m) by ring]
  rw [div_pow,mul_pow (2:ℝ),le_div_iff₀ (by positivity),hp]
  calc
    _ = (2:ℝ)^(2*m) * ((B * R^2)^(q*m) / ((q*m).factorial:ℝ)) := by
      rw [mul_pow B]
      unfold B
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.pow_div_factorial_le_exp _ (by unfold B; positivity) _).trans he) (by positivity)

/-- A radius bound uniform in the Taylor degree and the real drift on `[-1,1]`. -/
theorem lpNorm_X_le_div (hm : 1 ≤ m) (hξ : |ξ| ≤ 1) (R : ℝ) (hR : 0 < R) :
    lpNorm (X q ξ) (↑(2*m) : ℝ≥0∞) prob ≤ 2 * Real.exp (10 * (m:ℝ) * R^2) / R^q := by
  have hn : 0 < 2*m := by omega
  have hi : 0 ≤ ∫ ω, ‖X q ξ ω‖^(2*m) ∂prob :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [lpNorm_eq_integral_norm_rpow_toReal (Nat.cast_ne_zero.mpr hn.ne') (by finiteness)
    (memLp_X q m ξ).aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  rw [Real.rpow_inv_le_iff_of_pos hi (by positivity) (by exact_mod_cast hn),Real.rpow_natCast]
  exact (integral_norm_X_pow_le q m ξ hm hξ).trans (factorial_bound q m hm R hR)

theorem lpNorm_X_le (hm : 1 ≤ m) (hξ : |ξ| ≤ 1) (R : ℝ) (hR : 0 < R) :
    lpNorm (X q ξ) (↑(2*m) : ℝ≥0∞) prob ≤
      2 * Real.exp (10 * (m:ℝ) * R^2) * R^(-(q:ℤ)) := by
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv]
  exact lpNorm_X_le_div q m ξ hm hξ R hR

theorem eLpNorm_X_le (hm : 1 ≤ m) (hξ : |ξ| ≤ 1) (R : ℝ) (hR : 0 < R) :
    eLpNorm (X q ξ) (↑(2*m) : ℝ≥0∞) prob ≤
      ENNReal.ofReal (2 * Real.exp (10 * (m:ℝ) * R^2) * R^(-(q:ℤ))) := by
  rw [← ofReal_lpNorm (memLp_X q m ξ)]
  exact ENNReal.ofReal_le_ofReal (lpNorm_X_le q m ξ hm hξ R hR)

end Hubbard.TraceSystem

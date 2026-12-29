module

public import Hubbard.TraceReplica
public import Hubbard.TraceTensor
public import Hubbard.TracePower

/-!
# Even moments of the Brownian Euler product

The first `m` slots use the original coefficients, and the last `m`
use their entrywise conjugates. All slots see the same increments.
The replica limit therefore gives the actual even moments, including
the zeroth moment. The exponential bound counts each slot pair once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset NormedSpace
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian TraceTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_map_conj_le (A : Matrix ι ι ℂ) : ‖A.map conj‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => conj (x i))
  have hy : ‖y‖ = ‖x‖ := by simp [y,EuclideanSpace.norm_eq]
  have he : (A.map conj).mulVec x.ofLp = fun i => conj (A.mulVec y.ofLp i) := by
    funext i
    simp [Matrix.mulVec,dotProduct,y]
  change ‖(EuclideanSpace.equiv ι ℂ).symm ((A.map conj).mulVec x.ofLp)‖ ≤ ‖A‖ * ‖x‖
  rw [he,← hy]
  simpa [EuclideanSpace.norm_eq] using A.l2_opNorm_mulVec y

/-- Entrywise conjugation is isometric for the Hilbert space operator norm. -/
theorem norm_map_conj (A : Matrix ι ι ℂ) : ‖A.map conj‖ = ‖A‖ := by
  refine le_antisymm (norm_map_conj_le A) ?_
  have h : (A.map conj).map conj = A := by ext; simp
  simpa only [h] using norm_map_conj_le (A.map conj)

private theorem sum_pair_const (k : ℕ) (c : ℝ) :
    (∑ i : Fin k, ∑ j : Fin k with i < j, c) = (k:ℝ) * (k-1:ℝ) * c / 2 := by
  let F (i j : Fin k) := if i < j then c else 0
  simp only [sum_filter]
  change (∑ i, ∑ j, F i j) = _
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  calc
    _ = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i :=
      congrArg ((∑ i, ∑ j, F i j) + ·) sum_comm
    _ = ∑ i : Fin k, ∑ j : Fin k, (c - if i = j then c else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h|h|h
      · simp [F,h,h.ne,not_lt.mpr h.le]
      · subst j; simp [F]
      · simp [F,h,h.ne',not_lt.mpr h.le]
    _ = _ := by simp [sum_sub_distrib]; ring

/-- There are `k` drift terms and three contractions for every unordered
pair of distinct slots. -/
theorem norm_gen_le {k : ℕ} (D : Fin k → Matrix ι ι ℂ) (V : Fin k → Fin 3 → Matrix ι ι ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hD : ∀ i, ‖D i‖ ≤ R^2) (hV : ∀ i l, ‖V i l‖ ≤ R) :
    ‖gen D V‖ ≤ ((k:ℝ) + 3 * k * (k-1:ℝ) / 2) * R^2 := by
  rw [gen]
  calc
    _ ≤ (∑ _i : Fin k, R^2) + ∑ i : Fin k, ∑ j : Fin k with i < j, 3 * R^2 := by
      refine (norm_add_le ..).trans (add_le_add ?_ ?_)
      · exact (norm_sum_le ..).trans (sum_le_sum fun i _ =>
          (norm_single_le i _).trans (hD i))
      · refine (norm_sum_le ..).trans (sum_le_sum fun i _ =>
          (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
        calc
          _ ≤ ∑ _l : Fin 3, R^2 := by
            refine (norm_sum_le ..).trans (sum_le_sum fun l _ => ?_)
            rw [sq]
            exact (norm_pair_le i j _ _).trans (mul_le_mul (hV i l) (hV j l)
              (norm_nonneg _) hR)
          _ = _ := by simp
    _ = _ := by rw [sum_pair_const]; simp; ring

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (a b : ι) (m : ℕ)

def highD : Fin (m+m) → Matrix ι ι ℂ :=
  Fin.append (fun _ : Fin m => D) (fun _ : Fin m => D.map conj)

def highV : Fin (m+m) → Fin 3 → Matrix ι ι ℂ :=
  Fin.append (fun _ : Fin m => V) (fun _ : Fin m => fun l => (V l).map conj)

theorem norm_high_gen_le (R : ℝ) (hR : 0 ≤ R) (hD : ‖D‖ ≤ R^2) (hV : ∀ l, ‖V l‖ ≤ R) :
    ‖gen (highD D m) (highV V m)‖ ≤ 8 * ((m:ℝ)+1)^2 * R^2 := by
  have hd (i) : ‖highD D m i‖ ≤ R^2 := by
    cases i using Fin.addCases <;>
      simp only [highD,Fin.append_left,Fin.append_right,norm_map_conj] <;> exact hD
  have hv (i l) : ‖highV V m i l‖ ≤ R := by
    cases i using Fin.addCases <;>
      simp only [highV,Fin.append_left,Fin.append_right,norm_map_conj] <;> exact hV l
  refine (norm_gen_le _ _ hR hd hv).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg R))
  rw [Nat.cast_add]
  nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α := ℝ) m]

private theorem map_conj_E (N : ℕ) (ω : Ω) :
    (starRingEnd ℂ).mapMatrix (E D V N ω) =
      E (D.map conj) (fun l => (V l).map conj) N ω := by
  have hs (x) : (starRingEnd ℂ).mapMatrix (step D V N x) =
      step (D.map conj) (fun l => (V l).map conj) N x := by
    ext i j
    simp [RingHom.mapMatrix_apply,step,affine,Matrix.one_apply]
  simp only [E,P,map_list_prod,List.map_ofFn,Function.comp_def,hs]

theorem prod_high_E (N : ℕ) (ω : Ω) :
    (∏ i, E (highD D m i) (highV V m i) N ω a b) =
      ((‖E D V N ω a b‖^(2*m) : ℝ) : ℂ) := by
  rw [Fin.prod_univ_add]
  simp only [highD,highV,Fin.append_left,Fin.append_right,prod_const,card_univ,
    Fintype.card_fin,← map_conj_E,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← pow_mul]

theorem integrable_norm_E_pow (N : ℕ) :
    Integrable (fun ω => ‖E D V N ω a b‖^(2*m)) prob := by
  have h := integrable_prod_E (highD D m) (highV V m) N (fun _ => a) (fun _ => b)
  simp_rw [prod_high_E] at h
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using h.re

variable [Nonempty ι]

/-- The limiting moment is the real part of a specific replica entry. -/
theorem tendsto_integral_norm_E_pow_exp :
    Tendsto (fun N : ℕ => ∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob) atTop
      (𝓝 (exp (gen (highD D m) (highV V m)) (fun _ => a) (fun _ => b)).re) := by
  have h := tendsto_integral_prod_E (highD D m) (highV V m) (fun _ => a) (fun _ => b)
  simp_rw [prod_high_E,integral_complex_ofReal] at h
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp h

theorem tendsto_integral_norm_E_pow :
    Tendsto (fun N : ℕ => ∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob) atTop
      (𝓝 (limUnder atTop (fun N : ℕ => ∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob))) := by
  have h := tendsto_integral_norm_E_pow_exp D V a b m
  rw [h.limUnder_eq]
  exact h

theorem integral_norm_E_pow_bound :
    ∃ C > (0:ℝ), ∀ N : ℕ, (∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob) ≤ C := by
  obtain ⟨C,hC⟩ := (tendsto_integral_norm_E_pow_exp D V a b m).bddAbove_range
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),
    fun N => (hC (Set.mem_range_self N)).trans (le_max_right ..)⟩

theorem limUnder_integral_norm_E_pow_le (R : ℝ) (hR : 0 ≤ R)
    (hD : ‖D‖ ≤ R^2) (hV : ∀ l, ‖V l‖ ≤ R) :
    limUnder atTop (fun N : ℕ => ∫ ω, ‖E D V N ω a b‖^(2*m) ∂prob) ≤
      Real.exp (8 * ((m:ℝ)+1)^2 * R^2) := by
  rw [(tendsto_integral_norm_E_pow_exp D V a b m).limUnder_eq]
  exact (Complex.re_le_norm _).trans ((norm_entry_le _ _ _).trans
    ((TracePower.exp_norm_le _).trans
      (Real.exp_le_exp.mpr (norm_high_gen_le D V m R hR hD hV))))

end Hubbard.TraceReplica

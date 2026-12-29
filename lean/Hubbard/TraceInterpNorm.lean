module

public import Hubbard.TraceInterpValue
public import Hubbard.TraceSeriesNorm

/-!
# Interpolation errors for the trace and its drift derivative

On the disk of radius `2*r`, evaluating the series bounds at radius
`2*exp(24)*r` gives a factor `exp(-24)` per Taylor degree. Exactness
of interpolation through degree `N` then controls the error at the
complex target. The larger Taylor cutoff also pays for the increase
in the moment order in the second approximation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceNodes

theorem memLp_interp (r : ℝ) (N : ℕ) (b : Bool) (k : ℕ) (hk : 1 ≤ k) :
    MemLp (interp r N b) (↑(2*k) : ℝ≥0∞) prob :=
  memLp_finsetSum univ (f := fun i ω => TraceNodes.weight r N i * valueAt b (node r N i) ω)
    fun i _ => (memLp_valueAt b (node r N i) k hk).const_mul _

theorem memLp_approxZ (r : ℝ) (N d : ℕ) (b : Bool) (k : ℕ) :
    MemLp (approxZ r N d b) (↑(2*k) : ℝ≥0∞) prob :=
  memLp_finsetSum univ (f := fun i ω => TraceNodes.weight r N i * «partial» b d (node r N i) ω)
    fun i _ => (memLp_partial b d (node r N i) k).const_mul _

variable {r : ℝ} {N : ℕ}

/-- Interpolation of the degree-`N` partial sum is exact on every path. -/
theorem approxZ_eq_partial (hr : 0 < r) (hN : 1 ≤ N) (b : Bool) :
    approxZ r N N b = «partial» b N (target r) := by
  funext ω
  simp only [approxZ,«partial»,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← Finset.sum_mul,sum_weight_pow hr hN q (Nat.le_of_lt_succ (mem_range.mp hq))]

def interpNormScale : ℝ := seriesConst + 8 * seriesConst * (2 * Real.exp 24)^2

theorem one_le_interpNormScale : 1 ≤ interpNormScale := by
  have hc : 1 ≤ seriesConst := le_trans (by norm_num) four_le_seriesConst
  exact hc.trans (le_add_of_nonneg_right (by positivity))

namespace InterpNorm

private theorem degree_pos (hr : 1 ≤ r) (hN : interpNormScale * r^2 ≤ (N:ℝ)) : 1 ≤ N :=
  Nat.one_le_cast.mp
    ((one_le_mul_of_one_le_of_one_le one_le_interpNormScale (one_le_pow₀ hr)).trans hN)

private theorem disk (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ 2*r) :
    ‖z‖ ≤ 2 * Real.exp 24 * r / 2 := by
  have he : 2 ≤ Real.exp 24 := by linarith [Real.add_one_le_exp 24]
  linarith [mul_le_mul_of_nonneg_right he hr.le]

/-- At order `2*k` the series prefactor costs at most `exp(M*N)` provided
`k ≤ 8*M`. This applies to both `k = 2` and `k = 8*logDegree N`. -/
private theorem growth (hr : 1 ≤ r) (hN : interpNormScale * r^2 ≤ (N:ℝ))
    {k M : ℕ} (hM : 1 ≤ M) (hkM : k ≤ 8*M) :
    seriesConst * Real.exp (seriesConst * (k:ℝ) * (2 * Real.exp 24 * r)^2) ≤
      Real.exp ((M:ℝ) * N) := by
  have hc : 0 < seriesConst := lt_of_lt_of_le (by norm_num) four_le_seriesConst
  have hm : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hM
  have hk : (k:ℝ) ≤ 8 * (M:ℝ) := by exact_mod_cast hkM
  have he : seriesConst ≤ Real.exp seriesConst := by linarith [Real.add_one_le_exp seriesConst]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  calc
    _ ≤ seriesConst * ((M:ℝ)*r^2) +
        seriesConst * (8*(M:ℝ)) * (2 * Real.exp 24 * r)^2 :=
      add_le_add (le_mul_of_one_le_right hc.le (one_le_mul_of_one_le_of_one_le hm
        (one_le_pow₀ hr))) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hc.le)
          (sq_nonneg _))
    _ = (M:ℝ) * (interpNormScale * r^2) := by unfold interpNormScale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

private theorem tail (hr : 1 ≤ r) (hN : interpNormScale * r^2 ≤ (N:ℝ))
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hkM : k ≤ 8*M)
    (b : Bool) (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2*r) :
    lpNorm (valueAt b z - «partial» b d z) (↑(2*k) : ℝ≥0∞) prob ≤
      Real.exp ((M:ℝ) * N - 24 * ((d:ℝ)+1)) := by
  have hr' := zero_lt_one.trans_le hr
  have hR : 0 < 2 * Real.exp 24 * r := by positivity
  have ht : ‖z‖ / (2 * Real.exp 24 * r) ≤ Real.exp (-24) := by
    refine (div_le_iff₀ hR).mpr (hz.trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
  refine (lpNorm_valueAt_sub_partial_le b d z k hk _ hR (disk hr' hz)).trans ?_
  refine (mul_le_mul (growth hr hN hM hkM) (pow_le_pow_left₀ (by positivity) ht _)
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

/-- The growth of the requested moment order is absorbed by the Taylor
cutoff even after multiplying it by the interpolation degree. -/
theorem log_mul_le_taylor (N : ℕ) :
    (logDegree N : ℝ) * N ≤ (taylorDegree N : ℝ) := by
  have hn : 2 * (N:ℝ) ≤ Real.exp (10*(N:ℝ)) := by
    linarith [Real.add_one_le_exp (10*(N:ℝ)),Nat.cast_nonneg (α := ℝ) N]
  have hm : (logDegree N : ℝ) ≤ 2 * Real.exp (10*(N:ℝ)) := by
    unfold logDegree
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (10*(N:ℝ))).le,
      Real.one_le_exp (show 0 ≤ 10*(N:ℝ) by positivity)]
  calc
    _ ≤ 2 * Real.exp (10*(N:ℝ)) * N := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = Real.exp (10*(N:ℝ)) * (2 * (N:ℝ)) := by ring
    _ ≤ Real.exp (10*(N:ℝ)) * Real.exp (10*(N:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = Real.exp (20*(N:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Nat.le_ceil _

end InterpNorm

open InterpNorm

/-- Weighted Taylor replacement at an arbitrary degree and even moment order. -/
theorem lpNorm_interp_sub_approxZ_le (hr : 1 ≤ r) (hN : interpNormScale * r^2 ≤ (N:ℝ))
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (hkM : k ≤ 8*M) (b : Bool) (d : ℕ) :
    lpNorm (interp r N b - approxZ r N d b) (↑(2*k) : ℝ≥0∞) prob ≤
      Real.exp (2 * (N:ℝ) + ((M:ℝ) * N - 24 * ((d:ℝ)+1))) := by
  have hr' := zero_lt_one.trans_le hr
  have hN' := degree_pos hr hN
  let F := fun i => valueAt b (node r N i) - «partial» b d (node r N i)
  have hf (i) : MemLp (F i) (↑(2*k) : ℝ≥0∞) prob :=
    (memLp_valueAt _ _ k hk).sub (memLp_partial _ _ _ k)
  have he : interp r N b - approxZ r N d b = ∑ i, TraceNodes.weight r N i • F i := by
    funext ω
    simp only [interp,approxZ,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      F,mul_sub,Finset.sum_sub_distrib]
  have hp : 1 ≤ (↑(2*k) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2*k by omega)
  rw [he,Real.exp_add]
  refine (lpNorm_sum_le (s := univ) (fun i _ => (hf i).const_smul (TraceNodes.weight r N i))
    hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_norm_weight_le hr' hN') (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [lpNorm_const_smul,coe_nnNorm]
  refine mul_le_mul_of_nonneg_left (tail hr hN hk hM hkM b d ?_) (norm_nonneg _)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_node_le hr' hN' i

theorem lpNorm_target_le (hr : 1 ≤ r) (hN : interpNormScale * r^2 ≤ (N:ℝ)) (b : Bool) :
    lpNorm (valueAt b (target r)) 4 prob ≤ Real.exp (N:ℝ) := by
  have hr' := zero_lt_one.trans_le hr
  have h := (lpNorm_valueAt_le b (target r) 2 (by decide) (2 * Real.exp 24 * r)
    (by positivity) (disk hr' (norm_target_le hr'))).trans
      (growth hr hN (M := 1) le_rfl (by decide))
  norm_num at h
  exact h

theorem lpNorm_target_sub_interp_le (hr : 1 ≤ r)
    (hN : interpNormScale * r^2 ≤ (N:ℝ)) (b : Bool) :
    lpNorm (fun ω => valueAt b (target r) ω - interp r N b ω) 4 prob ≤
      Real.exp (-20 * (N:ℝ)) := by
  have hr' := zero_lt_one.trans_le hr
  have ht := tail hr hN (k := 2) (M := 1) (by decide) le_rfl (by decide) b N
    (norm_target_le hr')
  have hi := lpNorm_interp_sub_approxZ_le hr hN (k := 2) (M := 1)
    (by decide) le_rfl (by decide) b N
  rw [approxZ_eq_partial hr' (degree_pos hr hN)] at hi
  have hm := (memLp_valueAt b (target r) 2 (by decide)).sub (memLp_partial b N (target r) 2)
  norm_num at ht hi hm
  change lpNorm (valueAt b (target r) - interp r N b) 4 prob ≤ _
  rw [← sub_sub_sub_cancel_right _ _ («partial» b N (target r))]
  refine (lpNorm_sub_le hm (by norm_num)).trans ((add_le_add ht hi).trans ?_)
  have hn : 0 ≤ (N:ℝ) := by positivity
  calc
    _ ≤ Real.exp (-20*(N:ℝ)-1) + Real.exp (-20*(N:ℝ)-1) :=
      add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    _ ≤ Real.exp 1 * Real.exp (-20*(N:ℝ)-1) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem lpNorm_interp_sub_taylor_le (hr : 1 ≤ r)
    (hN : interpNormScale * r^2 ≤ (N:ℝ)) (b : Bool) :
    lpNorm (fun ω => interp r N b ω - approxZ r N (taylorDegree N) b ω)
      (↑(16 * logDegree N) : ℝ≥0∞) prob ≤ Real.exp (-30 * (N:ℝ)) := by
  have hm : 1 ≤ logDegree N := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hd : 20*(N:ℝ) ≤ (taylorDegree N : ℝ) :=
    (le_trans (by linarith : 20*(N:ℝ) ≤ 20*(N:ℝ)+1)
      (Real.add_one_le_exp _)).trans (Nat.le_ceil _)
  rw [show 16 * logDegree N = 2 * (8 * logDegree N) by omega]
  refine (lpNorm_interp_sub_approxZ_le hr hN (k := 8 * logDegree N) (by omega)
    hm le_rfl b (taylorDegree N)).trans (Real.exp_le_exp.mpr ?_)
  linarith [log_mul_le_taylor N,Nat.cast_nonneg (α := ℝ) N]

theorem interp_norm_bound :
    ∃ A ≥ (1:ℝ), ∀ r : ℝ, 1 ≤ r → ∀ N : ℕ, A * r^2 ≤ (N:ℝ) → ∀ b : Bool,
      lpNorm (valueAt b (target r)) 4 prob ≤ Real.exp (N:ℝ) ∧
      lpNorm (fun ω => valueAt b (target r) ω - interp r N b ω) 4 prob ≤
        Real.exp (-20 * (N:ℝ)) ∧
      lpNorm (fun ω => interp r N b ω - approxZ r N (taylorDegree N) b ω)
        (↑(16 * logDegree N) : ℝ≥0∞) prob ≤ Real.exp (-30 * (N:ℝ)) :=
  ⟨interpNormScale,one_le_interpNormScale,fun _ hr _ hN b =>
    ⟨lpNorm_target_le hr hN b,lpNorm_target_sub_interp_le hr hN b,
      lpNorm_interp_sub_taylor_le hr hN b⟩⟩

end Hubbard.TraceSystem

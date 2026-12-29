module

public import Hubbard.TraceSpectral
public import Hubbard.TraceCoeffMoment
public import Hubbard.TraceDriftBound
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Lᵖ bounds for the trace series and its drift derivative

The drift interpolation weights cost at most `exp (2*q)` at degree `q`.
Using the coefficient estimate at radius `exp 2 * R` cancels this cost.
On the half-radius disk the series from any starting degree is then
bounded by a geometric series in the same Lᵖ space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian

def coefAt (b : Bool) (q : ℕ) := if b then Xd q else X q 0

def valueAt (b : Bool) (z : ℂ) := if b then seriesDerivative z else series z 0

def «partial» (b : Bool) (d : ℕ) (z : ℂ) (ω : Ω) :=
  ∑ q ∈ range (d+1), z^q * coefAt b q ω

def seriesConst : ℝ := 10 * Real.exp 4

theorem four_le_seriesConst : 4 ≤ seriesConst := by
  unfold seriesConst
  linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)]

private theorem one_le_even {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (↑(2*m) : ℝ≥0∞) := by
  exact_mod_cast (show 1 ≤ 2*m by omega)

private theorem coefAt_true_ae (q : ℕ) :
    coefAt true q =ᵐ[prob] ∑ i, driftUnitWeight q 1 i • X q (driftUnitNode q i) := by
  filter_upwards [ae_deriv_X_unit q] with ω hω
  rw [Finset.sum_apply]
  exact hω

theorem memLp_coefAt (b : Bool) (q m : ℕ) :
    MemLp (coefAt b q) (↑(2*m) : ℝ≥0∞) prob := by
  cases b with
  | false => exact memLp_X q m 0
  | true =>
    rw [memLp_congr_ae (coefAt_true_ae q)]
    exact memLp_finsetSum' _ fun i _ => (memLp_X q m (driftUnitNode q i)).const_smul _

theorem memLp_partial (b : Bool) (d : ℕ) (z : ℂ) (m : ℕ) :
    MemLp («partial» b d z) (↑(2*m) : ℝ≥0∞) prob :=
  memLp_finsetSum (range (d+1)) (f := fun q ω => z^q * coefAt b q ω)
    fun q _ => (memLp_coefAt b q m).const_mul _

private theorem lpNorm_sample_le (b : Bool) (q m : ℕ) (hm : 1 ≤ m) (S : ℝ) (hS : 0 < S) :
    lpNorm (coefAt b q) (↑(2*m) : ℝ≥0∞) prob ≤
      Real.exp (2 * (q:ℝ)) * (2 * Real.exp (10 * (m:ℝ) * S^2) / S^q) := by
  cases b with
  | false =>
    refine (lpNorm_X_le_div q m 0 hm (by simp) S hS).trans ?_
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  | true =>
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (coefAt_true_ae q),toReal_eLpNorm]
    have hw : (∑ i, ‖driftUnitWeight q 1 i‖) ≤ Real.exp (2 * (q:ℝ)) := by
      simpa using sum_norm_driftUnitWeight_le q 1
    refine (lpNorm_sum_le (fun i _ => (memLp_X q m (driftUnitNode q i)).const_smul
      (driftUnitWeight q 1 i)) (one_le_even hm)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [lpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left
      (lpNorm_X_le_div q m _ hm (abs_driftUnitNode_le q i) S hS) (norm_nonneg _)

theorem lpNorm_coefAt_le (b : Bool) (q m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) :
    lpNorm (coefAt b q) (↑(2*m) : ℝ≥0∞) prob ≤
      2 * Real.exp (seriesConst * (m:ℝ) * R^2) / R^q := by
  refine (lpNorm_sample_le b q m hm (Real.exp 2 * R) (by positivity)).trans_eq ?_
  have h4 : Real.exp 2 ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he : 10 * (m:ℝ) * (Real.exp 2 * R)^2 = seriesConst * (m:ℝ) * R^2 := by
    rw [mul_pow,h4]
    unfold seriesConst
    ring
  rw [he,mul_pow (Real.exp 2),mul_comm 2 (q:ℝ),Real.exp_nat_mul]
  field_simp

private theorem lpNorm_term_le (b : Bool) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (R : ℝ) (hR : 0 < R) (q : ℕ) :
    lpNorm (fun ω => z^q * coefAt b q ω) (↑(2*m) : ℝ≥0∞) prob ≤
      2 * Real.exp (seriesConst * (m:ℝ) * R^2) * (‖z‖ / R)^q := by
  change lpNorm (z^q • coefAt b q) _ _ ≤ _
  rw [lpNorm_const_smul,coe_nnNorm,norm_pow]
  refine (mul_le_mul_of_nonneg_left (lpNorm_coefAt_le b q m hm R hR) (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

private theorem ae_summable_norm (b : Bool) (z : ℂ) :
    ∀ᵐ ω ∂prob, Summable (fun q : ℕ => ‖z^q * coefAt b q ω‖) := by
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hr : ‖z‖ / R < 1 := (div_lt_one hR).mpr (lt_add_one _)
  let f := fun (q : ℕ) ω => z^q * coefAt b q ω
  let p := (↑(2*1 : ℕ) : ℝ≥0∞)
  have hf (q) : MemLp (f q) p prob := (memLp_coefAt b q 1).const_mul _
  have hs : Summable (fun q => lpNorm (f q) p prob) :=
    Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) (lpNorm_term_le b z 1 le_rfl R hR)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left _)
  have he : (∑' q, eLpNorm (f q) p prob) =
      ENNReal.ofReal (∑' q, lpNorm (f q) p prob) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => lpNorm_nonneg) hs]
    exact tsum_congr fun q => (ofReal_lpNorm (hf q)).symm
  exact summable_norm_of_tsum_eLpNorm_ne_top (f := f) (one_le_even (m := 1) le_rfl)
    (he.trans_ne ENNReal.ofReal_ne_top)

/-- Both series converge on the whole complex plane on one event of
probability one. It suffices to test absolute convergence at integer radii. -/
theorem ae_hasSum_valueAt_all :
    ∀ᵐ ω ∂prob, ∀ (b : Bool) (z : ℂ),
      HasSum (fun q : ℕ => z^q * coefAt b q ω) (valueAt b z ω) := by
  have h := ae_all_iff.mpr fun b => ae_all_iff.mpr fun n : ℕ => ae_summable_norm b (n:ℂ)
  filter_upwards [h] with ω hω
  intro b z
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  have hs : Summable (fun q : ℕ => z^q * coefAt b q ω) := by
    refine Summable.of_norm_bounded (hω b n) fun q => ?_
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn.le q) (norm_nonneg _)
  have he : valueAt b z ω = ∑' q : ℕ, z^q * coefAt b q ω := by cases b <;> rfl
  rw [he]
  exact hs.hasSum

theorem ae_hasSum_valueAt (b : Bool) (z : ℂ) :
    ∀ᵐ ω ∂prob, HasSum (fun q : ℕ => z^q * coefAt b q ω) (valueAt b z ω) :=
  ae_hasSum_valueAt_all.mono fun _ h => h b z

/-- Pass the finite triangle inequality to an almost everywhere sum. -/
private theorem lpNorm_hasSum_half {p : ℝ≥0∞} (hp : 1 ≤ p) {A : ℝ} (hA : 0 ≤ A)
    {f : ℕ → Ω → ℂ} {g : Ω → ℂ} (hf : ∀ q, MemLp (f q) p prob)
    (hb : ∀ q, lpNorm (f q) p prob ≤ A * (1/2:ℝ)^q)
    (hs : ∀ᵐ ω ∂prob, HasSum (fun q => f q ω) (g ω)) :
    MemLp g p prob ∧ lpNorm g p prob ≤ A * 2 := by
  let S (n : ℕ) := ∑ q ∈ range n, f q
  have hm (n) : MemLp (S n) p prob := memLp_finsetSum' _ fun q _ => hf q
  have ht : ∀ᵐ ω ∂prob, Tendsto (fun n => S n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hs] with ω hω
    simpa only [S,Finset.sum_apply] using hω.tendsto_sum_nat
  have hbound (n) : eLpNorm (S n) p prob ≤ ENNReal.ofReal (A * 2) := by
    rw [← ofReal_lpNorm (hm n)]
    refine ENNReal.ofReal_le_ofReal ((lpNorm_sum_le (s := range n) (fun q _ => hf q) hp).trans ?_)
    refine (sum_le_sum fun q _ => hb q).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hA
  have hmeas (n) := (hm n).aestronglyMeasurable
  have he := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht) ht
  exact ⟨he.trans_lt ENNReal.ofReal_ne_top.lt_top,ENNReal.toReal_le_of_le_ofReal (by positivity) he⟩

/-- Starting at `k = 0` bounds the full series, and `k = d+1` bounds
the remainder after the degree-`d` polynomial. -/
private theorem series_from_bound (b : Bool) (k : ℕ) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (R : ℝ) (hR : 0 < R) (hz : ‖z‖ ≤ R/2) :
    MemLp (fun ω => valueAt b z ω - ∑ q ∈ range k, z^q * coefAt b q ω)
      (↑(2*m) : ℝ≥0∞) prob ∧
    lpNorm (fun ω => valueAt b z ω - ∑ q ∈ range k, z^q * coefAt b q ω)
      (↑(2*m) : ℝ≥0∞) prob ≤
        seriesConst * Real.exp (seriesConst * (m:ℝ) * R^2) * (‖z‖ / R)^k := by
  let r := ‖z‖ / R
  have hr : 0 ≤ r := div_nonneg (norm_nonneg z) hR.le
  have hr' : r ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  let A := 2 * Real.exp (seriesConst * (m:ℝ) * R^2) * r^k
  let f := fun (q : ℕ) ω => z^(q+k) * coefAt b (q+k) ω
  have hf (q) : MemLp (f q) (↑(2*m) : ℝ≥0∞) prob :=
    (memLp_coefAt b (q+k) m).const_mul _
  have hb (q) : lpNorm (f q) (↑(2*m) : ℝ≥0∞) prob ≤ A * (1/2:ℝ)^q := by
    refine (lpNorm_term_le b z m hm R hR (q+k)).trans ?_
    rw [Nat.add_comm q k,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' q) (by positivity)
  have hs : ∀ᵐ ω ∂prob, HasSum (fun q => f q ω)
      (valueAt b z ω - ∑ q ∈ range k, z^q * coefAt b q ω) := by
    filter_upwards [ae_hasSum_valueAt b z] with ω hω
    exact (hasSum_nat_add_iff' k).mpr hω
  obtain ⟨hmem,hbound⟩ := lpNorm_hasSum_half (one_le_even hm) (by unfold A; positivity) hf hb hs
  refine ⟨hmem,hbound.trans ?_⟩
  calc
    A * 2 = 4 * Real.exp (seriesConst * (m:ℝ) * R^2) * r^k := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right four_le_seriesConst (Real.exp_pos _).le) (pow_nonneg hr k)

theorem memLp_valueAt (b : Bool) (z : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    MemLp (valueAt b z) (↑(2*m) : ℝ≥0∞) prob := by
  simpa only [range_zero,sum_empty,sub_zero] using
    (series_from_bound b 0 z m hm (2*‖z‖+1) (by positivity) (by linarith)).1

theorem lpNorm_valueAt_le (b : Bool) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (R : ℝ) (hR : 0 < R) (hz : ‖z‖ ≤ R/2) :
    lpNorm (valueAt b z) (↑(2*m) : ℝ≥0∞) prob ≤
      seriesConst * Real.exp (seriesConst * (m:ℝ) * R^2) := by
  simpa only [range_zero,sum_empty,sub_zero,pow_zero,mul_one] using
    (series_from_bound b 0 z m hm R hR hz).2

theorem lpNorm_valueAt_sub_partial_le (b : Bool) (d : ℕ) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (R : ℝ) (hR : 0 < R) (hz : ‖z‖ ≤ R/2) :
    lpNorm (fun ω => valueAt b z ω - «partial» b d z ω) (↑(2*m) : ℝ≥0∞) prob ≤
      seriesConst * Real.exp (seriesConst * (m:ℝ) * R^2) * (‖z‖ / R)^(d+1) :=
  (series_from_bound b (d+1) z m hm R hR hz).2

/-- One constant for every order, radius, truncation degree and choice
of the trace or its drift derivative. -/
theorem series_norm_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (b : Bool) (d : ℕ) (z : ℂ),
      (∀ q : ℕ, MemLp (coefAt b q) (↑(2*m) : ℝ≥0∞) prob) ∧
      MemLp (valueAt b z) (↑(2*m) : ℝ≥0∞) prob ∧
      MemLp («partial» b d z) (↑(2*m) : ℝ≥0∞) prob ∧
      ∀ R : ℝ, 0 < R →
        (∀ q : ℕ, lpNorm (coefAt b q) (↑(2*m) : ℝ≥0∞) prob ≤
          2 * Real.exp (C * (m:ℝ) * R^2) / R^q) ∧
        (‖z‖ ≤ R/2 →
          lpNorm (valueAt b z) (↑(2*m) : ℝ≥0∞) prob ≤ C * Real.exp (C * (m:ℝ) * R^2) ∧
          lpNorm (fun ω => valueAt b z ω - «partial» b d z ω) (↑(2*m) : ℝ≥0∞) prob ≤
            C * Real.exp (C * (m:ℝ) * R^2) * (‖z‖ / R)^(d+1)) := by
  refine ⟨seriesConst,le_trans (by norm_num) four_le_seriesConst,?_⟩
  intro m hm b d z
  refine ⟨fun q => memLp_coefAt b q m,memLp_valueAt b z m hm,memLp_partial b d z m,?_⟩
  intro R hR
  exact ⟨fun q => lpNorm_coefAt_le b q m hm R hR,fun hz =>
    ⟨lpNorm_valueAt_le b z m hm R hR hz,lpNorm_valueAt_sub_partial_le b d z m hm R hR hz⟩⟩

end Hubbard.TraceSystem

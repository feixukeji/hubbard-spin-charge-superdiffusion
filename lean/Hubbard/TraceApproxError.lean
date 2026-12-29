module

public import Hubbard.TraceLpCurve
public import Hubbard.TraceInterpNorm
public import Hubbard.TraceContract

/-! # Error propagation for the polynomial logarithm -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceNodes TraceLog Real

namespace ApproxError

def Y (r : ℝ) (b : Bool) := valueAt b (target r)
def T (r : ℝ) (N : ℕ) (b : Bool) := approxZ r N (taylorDegree N) b
def A (r : ℝ) (N : ℕ) (ω : Ω) := cap N + argument (T r N false ω)
def R (r : ℝ) (N : ℕ) (ω : Ω) := rem N (T r N false ω)

variable {r : ℝ} {N : ℕ}

theorem hY (r : ℝ) (b : Bool) : MemLp (Y r b) 4 prob := memLp_value4 _ _

theorem hT (r : ℝ) (N : ℕ) (b : Bool) : MemLp (T r N b) 4 prob := by
  simpa [T] using memLp_approxZ r N (taylorDegree N) b 2

theorem hZT (r : ℝ) (N : ℕ) (b : Bool) :
    MemLp (interp r N b) (↑(16*logDegree N) : ℝ≥0∞) prob ∧
    MemLp (T r N b) (↑(16*logDegree N) : ℝ≥0∞) prob := by
  have hd : 1 ≤ logDegree N := Nat.ceil_pos.mpr (exp_pos _)
  rw [show 16*logDegree N = 2*(8*logDegree N) by omega]
  exact ⟨memLp_interp _ _ _ _ (by omega), memLp_approxZ ..⟩

theorem error_T (hr : 1 ≤ r) (hn : interpNormScale * r^2 ≤ (N:ℝ)) (b : Bool) :
    lpNorm (T r N b - Y r b) 4 prob ≤ 2 * exp (-20*(N:ℝ)) := by
  have hd : 1 ≤ logDegree N := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨hz,ht⟩ := hZT r N b
  have hp : (4:ℝ≥0∞) ≤ ↑(16*logDegree N : ℕ) := by
    exact_mod_cast (show 4 ≤ 16*logDegree N by omega)
  rw [lpNorm_sub_comm,two_mul]
  exact (TraceLp.triangle (by norm_num) (hY _ _) (hz.mono_exponent hp) _).trans
    (add_le_add (lpNorm_target_sub_interp_le hr hn b)
      ((TraceLp.lower (hz.sub ht) hp).trans ((lpNorm_interp_sub_taylor_le hr hn b).trans
        (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])))))

theorem bound_T (hr : 1 ≤ r) (hn : interpNormScale * r^2 ≤ (N:ℝ)) (b : Bool) :
    lpNorm (T r N b) 4 prob ≤ 3 * exp (N:ℝ) := by
  have h := lpNorm_add_le ((hT r N b).sub (hY r b)) (g := Y r b) (by norm_num)
  rw [sub_add_cancel] at h
  have hy : lpNorm (Y r b) 4 prob ≤ exp (N:ℝ) := lpNorm_target_le hr hn b
  linarith [error_T hr hn b, exp_le_exp.mpr
    (show -20 * (N:ℝ) ≤ N by linarith [Nat.cast_nonneg (α := ℝ) N])]

theorem value (hr : 1 ≤ r) (hn : interpNormScale * r^2 ≤ (N:ℝ))
    (ha : MemLp (A r N) 8 prob) (he : MemLp (R r N) 8 prob)
    (ha' : lpNorm (A r N) 8 prob ≤ exp (8*(N:ℝ)))
    (he' : lpNorm (R r N) 8 prob ≤ exp (-20*(N:ℝ))) :
    MemLp (logPoly r N 0 - f r 0) 4 prob ∧
    lpNorm (logPoly r N 0 - f r 0) 4 prob ≤ 3 * exp (-12*(N:ℝ)) := by
  let _ := TraceLp.eight
  have hD := (hT r N false).sub (hY r false)
  have hP := ha.mul he (r := 4)
  have hM := hP.add hD.norm
  have hm := (measurable_logPoly r N (hT r N false).aemeasurable).sub
    (memLp_f r).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂prob, ‖(logPoly r N 0 - f r 0) ω‖ ≤
      (A r N * R r N + fun w => ‖(T r N false - Y r false) w‖) ω :=
    Eventually.of_forall (value_dist r hr N)
  refine ⟨hM.mono' hm hb, (TraceLp.mono hm hM hb).trans
    ((lpNorm_add_le hP (by norm_num)).trans ?_)⟩
  rw [lpNorm_norm hD.aestronglyMeasurable]
  refine (add_le_add ((TraceLp.holder ha he).trans
    (mul_le_mul ha' he' lpNorm_nonneg (exp_pos _).le)) (error_T hr hn false)).trans ?_
  rw [← exp_add,show 8*(N:ℝ)+ -20*N = -12*N by ring]
  linarith [exp_le_exp.mpr (show -20*(N:ℝ) ≤ -12*N by linarith [Nat.cast_nonneg (α := ℝ) N])]

theorem derivError (hr : 1 ≤ r) (hn : interpNormScale * r^2 ≤ (N:ℝ))
    (he : MemLp (R r N) 8 prob)
    (he' : lpNorm (R r N) 8 prob ≤ exp (-20*(N:ℝ))) :
    MemLp (logPoly' r N - f' r) 2 prob ∧
    lpNorm (logPoly' r N - f' r) 2 prob ≤ 7 * exp (-19*(N:ℝ)) := by
  let _ := TraceLp.four
  have hD (b) := (hT r N b).sub (hY r b)
  have hU := (hY r true).norm
  have hV := (hT r N true).norm
  have he4 := he.mono_exponent (by norm_num : (4:ℝ≥0∞) ≤ 8)
  have h₁ := he4.mul hV (r := 2)
  have h₂ := (hD true).norm.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have h₃ := (hD false).norm.mul hU (r := 2)
  have hM := h₁.add (h₂.add h₃)
  have hm := (measurable_logPoly' r N (fun b => (hT r N b).aemeasurable)).sub
    (memLp_f' r).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂prob, ‖(logPoly' r N - f' r) ω‖ ≤
      (R r N * (fun w => ‖T r N true w‖) + ((fun w => ‖(T r N true - Y r true) w‖) +
       (fun w => ‖(T r N false - Y r false) w‖) * (fun w => ‖Y r true w‖))) ω :=
    ae_deriv_dist r hr N
  refine ⟨hM.mono' hm hb,(TraceLp.mono hm hM hb).trans ((lpNorm_add_le h₁ (by norm_num)).trans
    ((add_le_add (TraceLp.holder he4 hV) ((lpNorm_add_le h₂ (by norm_num)).trans
      (add_le_add (TraceLp.lower (hD true).norm (by norm_num))
        (TraceLp.holder (hD false).norm hU)))).trans ?_))⟩
  rw [lpNorm_norm (hT _ _ _).aestronglyMeasurable,lpNorm_norm (hY _ _).aestronglyMeasurable,
    lpNorm_norm (hD true).aestronglyMeasurable,lpNorm_norm (hD false).aestronglyMeasurable]
  have hR := (TraceLp.lower he (by norm_num : (4:ℝ≥0∞) ≤ 8)).trans he'
  have hY' : lpNorm (Y r true) 4 prob ≤ exp (N:ℝ) := lpNorm_target_le hr hn true
  refine (add_le_add (mul_le_mul hR (bound_T hr hn true) lpNorm_nonneg (exp_pos _).le)
    (add_le_add (error_T hr hn true)
      (mul_le_mul (error_T hr hn false) hY' lpNorm_nonneg (by positivity)))).trans ?_
  rw [mul_left_comm _ 3, mul_assoc 2, ← exp_add,show -20*(N:ℝ)+N = -19*N by ring]
  linarith [exp_le_exp.mpr (show -20*(N:ℝ) ≤ -19*N by linarith [Nat.cast_nonneg (α := ℝ) N])]

end ApproxError

open ApproxError

theorem logPoly_error {r : ℝ} (hr : 1 ≤ r) {N : ℕ} (hN : 2 ≤ N)
    (hn : interpNormScale * r^2 ≤ (N:ℝ)) :
    MemLp (logPoly r N 0 - f r 0) 4 prob ∧
    MemLp (logPoly' r N - f' r) 2 prob ∧
    lpNorm (logPoly r N 0 - f r 0) 4 prob +
      lpNorm (logPoly' r N - f' r) 2 prob ≤ 1 / r^2 := by
  obtain ⟨hz,ht⟩ := hZT r N false
  obtain ⟨he,he',ha,ha'⟩ := log_contract N hN _ _ hz ht (ae_interp_bound r hr N (by omega))
    (lpNorm_interp_sub_taylor_le hr hn false)
  obtain ⟨hv,hv'⟩ := ApproxError.value hr hn ha he ha' he'
  obtain ⟨hd,hd'⟩ := derivError hr hn he he'
  refine ⟨hv,hd,(add_le_add hv' hd').trans ?_⟩
  have h : r^2 ≤ (N:ℝ) := (le_mul_of_one_le_left (sq_nonneg r) one_le_interpNormScale).trans hn
  have hc := exp_le_exp.mpr (show -19*(N:ℝ) ≤ -12*N by linarith [Nat.cast_nonneg (α := ℝ) N])
  refine le_trans (by linarith : _ ≤ 10 * exp (-12*(N:ℝ))) ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith [add_one_le_exp (12*(N:ℝ)),sq_nonneg r])

end Hubbard.TraceSystem

module

public import Hubbard.LineCutIncrement
public import Hubbard.Statement

/-! # Lemma 4.2 for evolved spins, currents and current primitives -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Paper
open Line

variable (p : Model)

theorem EndPoint.approx (hf : p.h = 0) (t : ℝ) (e : EndPoint) :
    BandApprox p t (4*(1+|t|)) (e.eval p t) := by
  cases e with
  | spin a =>
    exact BandApprox.of_flow (spinAxis_even a 0) (state_spinAxis p a 0 hf) (norm_spinAxis_le a 0) t
  | current a =>
    exact BandApprox.of_flow (currentAxis_even a 0) (state_currentAxis p a 0) (norm_currentAxis_le a 0) t
  | primitive a =>
    exact BandApprox.of_integral (currentAxis_even a 0) (state_currentAxis p a 0) (norm_currentAxis_le a 0) t

private theorem four_absorption (B : ℝ) :
    ∀ᶠ R : ℕ in atTop,
      ((4*R:ℝ)*B)^2 * (bandRate p ^ R * bandMass p * (800*(8*(R:ℝ))^4)) ≤
        Real.exp (Real.log (bandRate p) / 2 * (R:ℝ)) := by
  let r := Real.exp (Real.log (bandRate p) / 2)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (Real.log_neg (bandRate_pos p) (bandRate_lt_one p)) (by norm_num))
  have he : bandRate p = r * r := by
    rw [show r = _ from rfl,← Real.exp_add,add_halves,Real.exp_log (bandRate_pos p)]
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 6 (Real.exp_pos _).le hr).mul_const
    ((4*B)^2 * bandMass p * (800*8^4))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with R h
  change (R:ℝ)^6 * r^R * _ < 1 at h
  conv_rhs => rw [mul_comm,Real.exp_nat_mul]
  change _ ≤ r^R
  conv_lhs => rw [he,mul_pow r r]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (pow_nonneg (Real.exp_pos _).le R) h.le)
  unfold r
  ring

/-- The scale is the minimum separation. An enlarged band with minimum
separation `R - 1` uses this statement at `R - 1`. The coefficient bound
is fixed before the scale is chosen. -/
theorem four (hf : p.h = 0) :
    ∃ c > (0:ℝ), ∀ B : ℝ, 0 ≤ B → ∀ᶠ R : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ cutFraction * R →
      (∀ (S : Finset ℤ) (v : ℤ → ℂ), S.card ≤ 4*R →
        (∀ i ∈ S, ‖v i‖ ≤ B) →
        (∀ i ∈ S, R ≤ i.natAbs) →
        (∀ i ∈ S, ∀ j ∈ S, (0 ≤ i ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j ≤ 0)) →
        ∀ x y, factorError p t S v x y ≤ Real.exp (-c * R)) ∧
      ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (cutDY p R))‖ ≤
        bandMass p * 1040 * Real.exp (-c * R) := by
  have hl := Real.log_neg (bandRate_pos p) (bandRate_lt_one p)
  refine ⟨-(Real.log (bandRate p)/2),by linarith,fun B hB => ?_⟩
  filter_upwards [eventually_ge_atTop 36,four_absorption p B] with R hR hab t ht
  have ht' := cutFraction_window (Set.mem_Icc.mpr ⟨abs_nonneg t,ht⟩) (Nat.cast_nonneg R)
  rw [abs_abs] at ht'
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hp := bandRate_pos p
  have hm := bandMass_pos p
  rw [neg_neg]
  constructor
  · intro S v hs hv hg hd x y
    refine ((x.approx p hf t).factor (y.approx p hf t) v hd hg hR ht'.2).trans
      (le_trans ?_ hab)
    have hh : (∑ i ∈ S, ‖v i‖) ≤ (4*R:ℝ)*B := by
      refine (Finset.sum_le_card_nsmul _ _ _ hv).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB
    have hx : 4*(1+|t|) ≤ 8*(R:ℝ) := by linarith [ht'.1.2]
    gcongr
  · refine (current_cutDY p hR ht'.2).trans ?_
    rw [mul_assoc,mul_comm (bandMass p * 1040)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    conv_lhs => rw [← Real.exp_log hp,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)

end Hubbard.Paper

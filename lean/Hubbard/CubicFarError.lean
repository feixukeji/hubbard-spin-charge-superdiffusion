module

public import Hubbard.CubicFarLeading

/-!
# Uniform error for all discarded contractions, including old derivatives

The sum over old sites is taken before applying the first derivative
bound. Thus no factor proportional to the length of the word enters
the final constant.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Filter

variable {p : Model} {m N : ℕ} {u ℓ D M R σ : ℝ} {f : Profile m}

def restoreCost (p : Model) := ‖scale p‖ * (cutCost + 1 + ‖oldScale p‖)

theorem restoreCost_nonneg (p : Model) : 0 ≤ restoreCost p := by
  have := cutCost_nonneg
  unfold restoreCost
  positivity

theorem restore_sum_le {L : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (Q : Option (Fin m) → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hq : ∑ i, Q i ≤ M)
    (X : LineHilbert p) (Y : Fin m → LineHilbert p)
    (hx : ‖X‖ ≤ L * (cutCost*M + Q none))
    (hy : ∀ i, ‖Y i‖ ≤ L * Q (some i)) :
    ‖scale p • X + ∑ i, oldScale p • scale p • Y i‖ ≤ L * (restoreCost p * M) := by
  have h₁ : Q none ≤ M := (Finset.single_le_sum (fun i _ => hQ i)
    (Finset.mem_univ none)).trans hq
  have h₂ : ∑ i, Q (some i) ≤ M := by
    rw [Fintype.sum_option] at hq
    linarith [hQ none]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  have hs : ‖∑ i, oldScale p • scale p • Y i‖ ≤ ‖oldScale p‖ * (‖scale p‖ * (L * M)) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ =>
      show ‖oldScale p • scale p • Y i‖ ≤ ‖oldScale p‖ * (‖scale p‖ * (L * Q (some i))) by
        rw [norm_smul,norm_smul]
        gcongr
        exact hy i).trans ?_)
    rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    gcongr
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hL)) (norm_nonneg _))
    hs).trans_eq ?_
  unfold restoreCost
  ring

theorem restoreError_bound (hh : p.h = 0) (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ)
    (hu : 1 ≤ u) (hn : (N:ℝ) ≤ u) (hσ : 1 ≤ σ) (hf : CoeffBound none σ f M)
    (b : Axis) (a : Fin m → Axis) :
    ‖restoreError hh D ℓ u f b a‖ ≤ farTotal p m (farRadius D ℓ) N * (restoreCost p * M) := by
  obtain ⟨Q,hQ,hq⟩ := hf.first
  have hq' := hq.trans (div_le_self hf.nonneg hσ)
  rw [restoreError,retainedLeading,tripleTerms,restoredLeading,restore_newLast hh hu,
    add_sub_add_comm,← smul_sub,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact restore_sum_le (farTotal_nonneg ..) hf.nonneg Q (fun i => (hQ i).nonneg) hq' _ _
    (restore_newOff hh hD hu hn hℓ hf.grid (hQ none) b a)
    (fun i => restore_oldLeading hh hD hu hn ℓ i (hQ (some i)) b a)

theorem FarScale.restoreError_bound (hs : FarScale p N R) (hh : p.h = 0)
    (hm : (m:ℝ) ≤ 10 * Real.log R) (hD : 0 ≤ D) (hD' : D ≤ R)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ R) (hu : R^(1/4:ℝ) ≤ u)
    (hσ : 1 ≤ σ) (hf : CoeffBound none σ f M)
    (b : Axis) (a : Fin m → Axis) :
    R^N * ‖restoreError hh D ℓ u f b a‖ ≤ restoreCost p * M := by
  have hR := zero_le_one.trans hs.1
  have h := (Real.one_le_rpow hs.1 (show (0:ℝ) ≤ 1/4 by norm_num)).trans hu
  have hn := (Nat.floor_le (Real.rpow_nonneg hR (1/4:ℝ))).trans hu
  refine (mul_le_mul_of_nonneg_left
    (Cubic.restoreError_bound hh hD hℓ h hn hσ hf b a) (pow_nonneg hR N)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (restoreCost_nonneg p) hf.nonneg)
    (hs.2 m D ℓ hm hD hD' (zero_le_one.trans hℓ) hℓ')

theorem FarScale.restoreError_rpow (hs : FarScale p 1 R) (hh : p.h = 0)
    (hm : (m:ℝ) ≤ 10 * Real.log R) (hD : 0 ≤ D) (hD' : D ≤ R)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ R) (hu : R^(1/4:ℝ) ≤ u)
    (hσ : 1 ≤ σ) (hf : CoeffBound none σ f M)
    (b : Axis) (a : Fin m → Axis) :
    ‖restoreError hh D ℓ u f b a‖ ≤ restoreCost p * R^(-1/8:ℝ) * M := by
  have hr := zero_lt_one.trans_le hs.1
  have he := hs.restoreError_bound hh hm hD hD' hℓ hℓ' hu hσ hf b a
  rw [pow_one] at he
  have hpow : R⁻¹ ≤ R^(-1/8:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hs.1 (by norm_num)
  refine ((le_inv_mul_iff₀ hr).mpr he).trans ?_
  rw [mul_right_comm (restoreCost p),mul_comm (restoreCost p * M)]
  exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (restoreCost_nonneg p) hf.nonneg)

end Hubbard.Line.Cubic

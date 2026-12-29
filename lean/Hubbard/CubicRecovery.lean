module

public import Hubbard.CubicTail
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Error of the one-step coefficient recovery

The result is norm-valued. In particular it applies to a vector of
coefficients indexed by all old configurations, with its Euclidean norm.
The shift cost and the exponentially small cutoff error are separated.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

variable (p : Model) {θ : ℝ → ℝ} {ℓ : ℝ} {m : ℕ}

def firstMoment : ℝ := ∑' r : ℤ, ‖pairCov p r‖ * (1 + (r.natAbs:ℝ))

theorem firstMoment_summable :
    Summable (fun r : ℤ => ‖pairCov p r‖ * (1 + (r.natAbs:ℝ))) := by
  have hp := rate_pos p
  have h : ‖rate p‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hp]; exact rate_lt_one p
  have hs : Summable (fun n : ℕ => pairBound p * rate p ^ n * (1+(n:ℝ))) := by
    have h₁ := summable_geometric_of_lt_one hp.le (rate_lt_one p)
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 1 h
    exact ((h₁.add h₂).mul_left (pairBound p)).congr fun n => by simp only [pow_one]; ring
  have hi : Summable (fun r : ℤ => pairBound p * rate p ^ r.natAbs * (1+(r.natAbs:ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hs
  refine hi.of_norm_bounded fun r => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pairCov_bound p r) (by positivity)

theorem firstMoment_nonneg : 0 ≤ firstMoment p := tsum_nonneg fun _ => by positivity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For a coefficient valued in a normed space one can treat the old
coordinates simultaneously. The displacement r is measured from the
left endpoint of the new current bond. -/
def recovery (θ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → V) (x : ℝ) :=
  scale p • ∑ r ∈ offsets ℓ, ((bondWeight θ ℓ r:ℂ) * pairCov p r) • f (x + shiftArg r)

theorem recovery_pair {s : Finset ℤ} (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    {f : ℝ → ℂ} (hs : Covers s (kernel θ ℓ f)) (x : ℤ) :
    recovery p θ ℓ f x = scale p * pair s (kernel θ ℓ f) (densityPair p .spin) x := by
  rw [recovery,pair_kernel hθ hℓ hs,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_eq_mul,pairCov]
  ring

theorem recovered_eq {s : Finset ℤ} (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    {f : ℝ → ℂ} (hs : Covers s (kernel θ ℓ f)) :
    recovered p s (kernel θ ℓ f) =
      ∑ x ∈ s, recovery p θ ℓ f x • currentAxis .x x := by
  unfold recovered surviving
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [recovery_pair p hθ hℓ hs,smul_smul]

theorem recovery_sub (θ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → V) (x : ℝ) :
    recovery p θ ℓ f x - coefficient p θ ℓ • f x =
      scale p • ∑ r ∈ offsets ℓ, ((bondWeight θ ℓ r:ℂ) * pairCov p r) •
        (f (x + shiftArg r) - f x) := by
  unfold recovery coefficient
  rw [mul_smul,Finset.sum_smul,← smul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_sub,pairCov]

theorem recovery_shift_error (hθ : Cutoff θ) (ℓ : ℝ) (f : ℝ → V) (x : ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ r ∈ offsets ℓ, ‖f (x+shiftArg r) - f x‖ ≤ D * (1 + (r.natAbs:ℝ))) :
    ‖recovery p θ ℓ f x - coefficient p θ ℓ • f x‖ ≤
      ‖scale p‖ * (D * firstMoment p) := by
  rw [recovery_sub,norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  have h := (firstMoment_summable p).sum_le_tsum (offsets ℓ) (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hD)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hw : ‖(bondWeight θ ℓ r:ℂ) * pairCov p r‖ ≤ ‖pairCov p r‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (bondWeight_le hθ _ _) (norm_nonneg _)).trans_eq
      (one_mul _)
  rw [norm_smul]
  exact (mul_le_mul hw (hf r hr) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

/-- The analytic shift input is only needed on the offsets used in (G). -/
theorem recovery_error (hθ : Cutoff θ) (hm : (m:ℝ) + 1 ≤ ℓ)
    (f : ℝ → V) (x : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ r ∈ offsets ℓ, ‖f (x+shiftArg r) - f x‖ ≤ D * (1 + (r.natAbs:ℝ))) :
    ‖recovery p θ ℓ f x - f x‖ ≤
      ‖scale p‖ * (D * firstMoment p) + tailCost p * bandRate p ^ m * ‖f x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (coefficient p θ ℓ • f x) _).trans
    (add_le_add (recovery_shift_error p hθ ℓ f x hD hf) ?_)
  have he : coefficient p θ ℓ • f x - f x = (coefficient p θ ℓ - 1) • f x := by
    rw [sub_smul,one_smul]
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right (coefficient_error p hθ hm) (norm_nonneg _)

theorem recovery_lipschitz (hθ : Cutoff θ) (hm : (m:ℝ) + 1 ≤ ℓ)
    (f : ℝ → V) (x : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ u v, ‖f u - f v‖ ≤ D * |u-v|) :
    ‖recovery p θ ℓ f x - f x‖ ≤
      ‖scale p‖ * (D/3 * firstMoment p) + tailCost p * bandRate p ^ m * ‖f x‖ := by
  refine recovery_error p hθ hm f x (by positivity) fun r _ => ?_
  refine (hf _ _).trans ?_
  rw [add_sub_cancel_left,shiftArg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h := abs_add_le (1:ℝ) (r:ℝ)
  rw [abs_one,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  linarith [mul_le_mul_of_nonneg_left h hD]

end Hubbard.Line.Cubic

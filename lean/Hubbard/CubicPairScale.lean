module

public import Hubbard.CubicPrimitiveBound
import Mathlib.Tactic.FieldSimp

/-!
# Uniform error of pair recovery at active scales

Take the cutoff length minus one and round it down. Its exponentially
small tail, multiplied by the width, is bounded by the first moment of
the geometric majorant. This avoids any integer restriction on the
current width.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {R ρ δ ℓ d : ℝ} {θ : ℝ → ℝ}

def pairRateMoment (p : Model) := ∑' k : ℕ, ((k:ℝ)+2) * bandRate p ^ k

theorem pairRateMoment_nonneg (p : Model) : 0 ≤ pairRateMoment p := by
  have hp := bandRate_pos p
  exact tsum_nonneg fun _ => by positivity

theorem pairRateMoment_bound (p : Model) (ℓ : ℝ) :
    ℓ * bandRate p ^ ⌊ℓ-1⌋₊ ≤ pairRateMoment p := by
  have hp := bandRate_pos p
  have hq : ‖bandRate p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hp]
    exact bandRate_lt_one p
  have h₁ := summable_geometric_of_lt_one hp.le (bandRate_lt_one p)
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have hs : Summable (fun k : ℕ => ((k:ℝ)+2) * bandRate p ^ k) :=
    (h₂.add (h₁.mul_left 2)).congr fun k => by simp only [pow_one]; ring
  refine (mul_le_mul_of_nonneg_right (show ℓ ≤ (⌊ℓ-1⌋₊:ℝ)+2 by
    linarith [Nat.lt_floor_add_one (ℓ-1)]) (by positivity)).trans ?_
  exact hs.le_tsum ⌊ℓ-1⌋₊ (fun k _ => by positivity)

def pairRecoveryCost (p : Model) (ρ δ : ℝ) :=
  physicalCost p * (‖scale p‖ * firstMoment p / (3*ρ) +
    tailCost p * pairRateMoment p) / δ

theorem pairRecoveryCost_nonneg (p : Model) (hρ : 0 < ρ) (hδ : 0 < δ) :
    0 ≤ pairRecoveryCost p ρ δ := by
  have := physicalCost_pos p
  have := firstMoment_nonneg p
  have := pairRateMoment_nonneg p
  have := tailCost_nonneg p
  unfold pairRecoveryCost
  positivity

theorem pairCost_width (p : Model) (hρ : 0 < ρ) (hd : 0 < d) (hw : ℓ ≤ d) :
    pairCost p (ρ*d) ⌊ℓ-1⌋₊ * ℓ ≤
      physicalCost p * (‖scale p‖ * firstMoment p / (3*ρ) + tailCost p * pairRateMoment p) := by
  have h₁ := firstMoment_nonneg p
  rw [pairCost,mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (physicalCost_pos p).le
  · refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
    field_simp
  · rw [mul_assoc,mul_comm _ ℓ]
    exact mul_le_mul_of_nonneg_left (pairRateMoment_bound p ℓ) (tailCost_nonneg p)

theorem pairCost_scale (p : Model) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hR : 1 ≤ R) (hact : R^(1/2:ℝ) < d) (hw : ℓ ≤ d) (hl : δ*d ≤ ℓ) :
    pairCost p (ρ*d) ⌊ℓ-1⌋₊ ≤ pairRecoveryCost p ρ δ * R^(-1/8:ℝ) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 < d := lt_trans (by positivity) hact
  have h₀ : 0 < ℓ := (mul_pos hδ hd).trans_le hl
  have hu : R^(1/8:ℝ) ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1:ℝ)/8 ≤ 1/2)).trans hact.le
  have hq := firstMoment_nonneg p
  have hq' := pairRateMoment_nonneg p
  have hc := physicalCost_pos p
  have ht := tailCost_nonneg p
  refine ((le_div_iff₀ h₀).mpr (pairCost_width p hρ hd hw)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_left hu hδ.le).trans hl)).trans_eq ?_)
  rw [pairRecoveryCost,neg_div,Real.rpow_neg hr.le]
  ring

theorem Node.pairError_bound (x : Node R ρ) (hr : PhysicalScale p 10 (1/4) R)
    (hθ : Cutoff θ) (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hact : R^(1/2:ℝ) < x.d) (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d / 100) (hl : δ*x.d ≤ ℓ) :
    ‖pairError p θ R ℓ x.f x.b x.a‖ ≤ pairRecoveryCost p ρ δ * R^(-1/8:ℝ) * x.M := by
  have hn : (⌊ℓ-1⌋₊:ℝ)+1 ≤ ℓ := by
    linarith [Nat.floor_le (show 0 ≤ ℓ-1 by linarith)]
  exact ((x.relativeScale hr hw hw').pairError_bound x.coeff x.span x.geo.ordered hθ hn
    x.b x.a).trans (mul_le_mul_of_nonneg_right
      (pairCost_scale p hρ hδ hR hact (by linarith) hl) x.coeff.nonneg)

end Hubbard.Line.Cubic

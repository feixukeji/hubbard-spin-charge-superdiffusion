module

public import Hubbard.CubicLayers
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Choosing the scale fractions and the contraction exponent

The constants are selected in the order required for the cubic recursion.
The geometric series at exponent one quarter majorizes all smaller
exponents, so one only needs continuity of a single positive real power.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line.Cubic

def fraction (K : ℕ) (ε : ℝ) := ε / (16:ℝ)^(K-1)

def width (K : ℕ) (ε d : ℝ) (j : ℕ) := (16:ℝ)^j * fraction K ε * d

def childScale (K : ℕ) (ε d : ℝ) (n : ℕ) := dyadic (fraction K ε * d) n

def multiplier (C : ℝ) (K : ℕ) (ε : ℝ) := C * ((Real.sqrt K)⁻¹ + ε)

def weightedRatio (κ : ℝ) := (2:ℝ) ^ (κ - 1/2)

variable {K j n : ℕ} {ε d C κ : ℝ}

theorem fraction_pos (K : ℕ) (hε : 0 < ε) : 0 < fraction K ε := by
  unfold fraction
  positivity

theorem fraction_le (K : ℕ) (hε : 0 ≤ ε) : fraction K ε ≤ ε :=
  div_le_self hε (one_le_pow₀ (by norm_num))

theorem width_lower (K : ℕ) (hε : 0 ≤ ε) (hd : 0 ≤ d) (j : ℕ) :
    fraction K ε * d ≤ width K ε d j := by
  rw [width, mul_assoc]
  exact le_mul_of_one_le_left (by unfold fraction; positivity)
    (one_le_pow₀ (by norm_num))

theorem width_upper (hε : 0 ≤ ε) (hd : 0 ≤ d) (hj : j < K) :
    width K ε d j ≤ ε*d := by
  unfold width fraction
  apply mul_le_mul_of_nonneg_right _ hd
  rw [← mul_div_assoc, div_le_iff₀ (by positivity),mul_comm ε]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε

theorem width_separated {i : ℕ} (K : ℕ) (hε : 0 ≤ ε) (hd : 0 ≤ d) (h : i < j) :
    16 * width K ε d i ≤ width K ε d j := by
  have hf : 0 ≤ fraction K ε := by unfold fraction; positivity
  rw [width,width,← mul_assoc,← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hf) hd

theorem childScale_pos (K : ℕ) (hε : 0 < ε) (hd : 0 < d) (n : ℕ) :
    0 < childScale K ε d n := dyadic_pos (mul_pos (fraction_pos K hε) hd) n

theorem childScale_width (K : ℕ) (hε : 0 ≤ ε) (hd : 0 ≤ d) (j n : ℕ) :
    childScale K ε d n ≤ dyadic (width K ε d j) n :=
  div_le_div_of_nonneg_right (width_lower K hε hd j) (by positivity)

theorem childScale_half (K : ℕ) (hε : 0 ≤ ε) (he : ε ≤ 1/100) (hd : 0 ≤ d) (n : ℕ) :
    2 * childScale K ε d n ≤ d := by
  have hh := (dyadic_le (by unfold fraction; positivity : 0 ≤ fraction K ε * d) n).trans
    (mul_le_mul_of_nonneg_right ((fraction_le K hε).trans he) hd)
  unfold childScale
  linarith

theorem weightedRatio_pos (κ : ℝ) : 0 < weightedRatio κ := by
  unfold weightedRatio
  positivity

theorem weightedRatio_lt_one (hκ : κ ≤ 1/4) : weightedRatio κ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem weightedRatio_mono : Monotone weightedRatio :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem weightedRatio_nat (κ : ℝ) (n : ℕ) :
    weightedRatio κ ^ n = (2:ℝ)^(-(n:ℝ)*(1/2-κ)) := by
  rw [weightedRatio, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

theorem weightedRatio_sum (hκ : κ ≤ 1/4) :
    HasSum (fun n : ℕ => (2:ℝ)^(-(n:ℝ)*(1/2-κ))) (1-weightedRatio κ)⁻¹ := by
  simp_rw [← weightedRatio_nat]
  exact hasSum_geometric_of_lt_one (weightedRatio_pos κ).le (weightedRatio_lt_one hκ)

theorem exists_weight_exponent {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/4 ∧ r ^ (-κ) ≤ 2 := by
  have hc : Continuous (fun x : ℝ => r ^ (-x)) :=
    continuous_const.rpow continuous_id.neg (fun _ => Or.inl hr.ne')
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0, r^(-x) < 2 :=
    eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 0).eventually
      (gt_mem_nhds (by norm_num)))
  obtain ⟨κ,h₁,h₂,h₃⟩ := (h.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and self_mem_nhdsWithin)).exists
  exact ⟨κ,h₃,h₂,h₁.le⟩

/-- The numerical requirements for a single choice of all scales. -/
structure GainParameters (C : ℝ) where
  K : ℕ
  ε : ℝ
  κ : ℝ
  K_pos : 0 < K
  eps_pos : 0 < ε
  eps_small : ε ≤ 1/100
  kappa_pos : 0 < κ
  kappa_small : κ < 1/4
  unweighted : multiplier C K ε * (1-weightedRatio 0)⁻¹ < 1/4
  weighted : multiplier C K ε * (fraction K ε)^(-κ) * (1-weightedRatio κ)⁻¹ ≤ 1/2

theorem gainParameters_nonempty (hC : 0 < C) : Nonempty (GainParameters C) := by
  let b := 1 - weightedRatio (1/4)
  have hb : 0 < b := sub_pos.mpr (weightedRatio_lt_one le_rfl)
  let ε := min (1/100) (b/(16*C))
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1/100 := min_le_left ..
  have he' : ε * (16*C) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨K,hK⟩ := exists_nat_gt ((ε⁻¹)^2)
  have h₀ : (0:ℝ) < K := (sq_nonneg _).trans_lt hK
  have hk : 0 < K := by exact_mod_cast h₀
  have hg := Real.sqrt_le_sqrt hK.le
  rw [Real.sqrt_sq (by positivity)] at hg
  have hs : (Real.sqrt K)⁻¹ ≤ ε := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hg
  have hu : multiplier C K ε < b/4 := by
    unfold multiplier
    linarith [mul_le_mul_of_nonneg_left hs hC.le]
  have hu' : 0 ≤ multiplier C K ε := by unfold multiplier; positivity
  obtain ⟨κ,hκ,hκ',hw⟩ := exists_weight_exponent (fraction_pos K hε)
  refine ⟨K,ε,κ,hk,hε,he,hκ,hκ',?_,?_⟩
  · have hp := sub_pos.mpr (weightedRatio_lt_one (by norm_num : (0:ℝ) ≤ 1/4))
    rw [← div_eq_mul_inv, div_lt_iff₀ hp]
    unfold b at hu
    linarith [weightedRatio_mono (by norm_num : (0:ℝ) ≤ 1/4)]
  · have hp := sub_pos.mpr (weightedRatio_lt_one hκ'.le)
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    unfold b at hu
    linarith [mul_le_mul_of_nonneg_left hw hu', weightedRatio_mono hκ'.le]

end Hubbard.Line.Cubic

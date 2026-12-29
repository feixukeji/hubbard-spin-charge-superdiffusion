module

public import Hubbard.YangianHalfLine
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Open-chain current overlap and the half-line spin response

The error made by removing the reflection weights is bounded by a
constant divided by the physical length L+1. The limiting half-line
response was constructed from the finite Gibbs states.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line
open Fock Yangian

variable (p : Model)

def edgeOverlap (L : ℕ) : ℂ :=
  openExpect p (Chain.J (L+1) .spin * openY (L+1) (fun _ => 1) p.U) / ((L:ℂ)+1)

def edgeCorrection (L : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (L+1), (2*(i:ℂ)+1) * edgePair p L i

def edgeWeightCost : ℝ := ∑' i : ℕ, (2*(i:ℝ)+1) * (8*rate p ^ i)

lemma edgeWeight_summable :
    Summable (fun i : ℕ => (2*(i:ℝ)+1) * (8*rate p ^ i)) := by
  have hp := rate_pos p
  have h : ‖rate p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hp]; exact rate_lt_one p
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 16
  have h₂ := (summable_geometric_of_lt_one hp.le (rate_lt_one p)).mul_left 8
  exact (h₁.add h₂).congr fun i => by simp only [pow_one]; ring

theorem edgeCorrection_bound (hf : p.h = 0) (L : ℕ) :
    ‖edgeCorrection p L‖ ≤ edgeWeightCost p := by
  have hp := rate_pos p
  unfold edgeCorrection edgeWeightCost
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((edgeWeight_summable p).sum_le_tsum (Finset.range (L+1)) (fun _ _ => by positivity)))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  refine mul_le_mul ?_ (edgePair_bound p hf L i) (norm_nonneg _) (by positivity)
  simpa only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_one]
    using norm_add_le (2*(i:ℂ)) 1

theorem edgeOverlap_formula (hf : p.h = 0) (hU : p.U ≠ 0) (L : ℕ) :
    edgeOverlap p L = (2 / (p.U:ℂ)) *
      (edgeResponse p L - edgeCorrection p L / ((L:ℂ)+1)) := by
  rw [edgeOverlap, openExpect, hf, finiteedge_weighted _ _ hU,
    edgeResponse_eq, edgeCorrection, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edgePair_eq, openExpect, hf, (spinZ_commute i 0).eq]
  have hn : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by omega)
  field_simp
  ring

theorem edgeOverlap_bound (hf : p.h = 0) (hU : p.U ≠ 0) (L : ℕ) :
    ‖edgeOverlap p L - (2 / (p.U:ℂ)) * edgeResponse p L‖ ≤
      ‖2 / (p.U:ℂ)‖ * edgeWeightCost p / ((L:ℝ)+1) := by
  rw [edgeOverlap_formula p hf hU, mul_sub, sub_right_comm, sub_self,
    zero_sub, norm_neg, norm_mul, norm_div (edgeCorrection p L), ← mul_div_assoc]
  have hnorm : ‖(L:ℂ)+1‖ = (L:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (L+1)
  rw [hnorm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (edgeCorrection_bound p hf L)
    (norm_nonneg _)) (by positivity)

/-- Existence of the ordinary open-chain overlap per site and equality
with 2/U times the response of the endpoint spin. -/
theorem edgeOverlap_limit (hf : p.h = 0) (hU : p.U ≠ 0) :
    Tendsto (edgeOverlap p) atTop (𝓝 ((2 / (p.U:ℂ)) * halfResponse p)) := by
  have he : Tendsto (fun L => edgeOverlap p L - (2 / (p.U:ℂ)) * edgeResponse p L)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (edgeOverlap_bound p hf hU) ?_
    apply tendsto_const_nhds.div_atTop
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [sub_add_cancel, zero_add] using he.add
    ((edgeResponse_limit p hf).const_mul (2 / (p.U:ℂ)))

end Hubbard.Line

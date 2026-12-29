module

public import Hubbard.LineBandEstimate

/-!
# Uniform negligibility of the four-point remainder for times up to R
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line

theorem band_tail_small (p : Model) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ (R:ℝ) →
      (bandRate p ^ R * bandMass p * (800*(4*(1+|t|))^4)) * ((R:ℝ)^3) ≤ 1 := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 7 (bandRate_pos p).le
    (bandRate_lt_one p)).mul_const (bandMass p * (800*8^4))
  rw [zero_mul] at hh
  filter_upwards [eventually_ge_atTop 1, hh.eventually (gt_mem_nhds zero_lt_one)] with R hR h
  intro t ht
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hp := bandRate_pos p
  have hm := bandMass_pos p
  have h₁ : 4*(1+|t|) ≤ 8*(R:ℝ) := by linarith
  calc
    _ ≤ bandRate p ^ R * bandMass p * (800*(8*(R:ℝ))^4) * ((R:ℝ)^3) := by gcongr
    _ = (R:ℝ)^7 * bandRate p ^ R * (bandMass p * (800*8^4)) := by ring
    _ ≤ 1 := le_of_lt h

end Hubbard.Line
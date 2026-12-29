module

public import Hubbard.TraceClass

/-! # Physical moment tests on all sufficiently long even rings -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line.RingTest
open RingSeries TraceBudget

variable (p : Model) (hβ : 0 < p.β) (hu : p.U ≠ 0) (hh : p.h = 0)
include hβ hu hh

theorem moment_tests :
    ∃ (j : ℕ) (C a M : ℝ), 0 < C ∧ 0 < a ∧ 0 ≤ M ∧ MomentTests p .spin j C a M := by
  obtain ⟨C₀,h₀,h⟩ := RingSeries.moments (ι := ℕ) p hβ hu hh
  obtain ⟨j,hj,hb⟩ := totalSignal_lower
  obtain ⟨M,hM,hv⟩ := totalVariance_upper
  let C := max C₀ (costRate+2)
  have hc : C₀ ≤ C := le_max_left ..
  have hc' := h₀.trans hc
  have hn : TraceSystem.response p ≠ 0 :=
    div_ne_zero (ordinaryEdge_ne_zero p hβ.le hh hu)
      (mul_ne_zero (by norm_num) (susceptibility_pos p .spin).ne')
  refine ⟨j,C,|TraceSystem.response p|/3,M,by linarith,by positivity,hM,?_⟩
  intro k hk
  let P := tests j k
  let d := budget j k
  have ha := admissible_index ((valid_tests j k).admissible (mass_tests hj k))
  refine ⟨d,totalVariance j k,TraceSystem.response p * totalSignal j k,
    (budget_bound hj k).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))),hv j k hj hk,?_,?_⟩
  · rw [abs_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hb k).trans (le_abs_self _)) (abs_nonneg _)
  intro n hL
  have hn := length_of_cost hc' hL
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨h₁,h₂,h₃⟩ := h C hc d (index P) (coeffAt P) (wordAt P) ha n hn
  rw [variance,poly_index] at h₁
  rw [overlap,slope_index] at h₂
  refine ⟨test p (index P) (coeffAt P) (wordAt P) n,test_self ..,?_,h₂,h₃⟩
  have he := (Complex.abs_re_le_norm _).trans h₁
  rw [Complex.sub_re,Complex.ofReal_re] at he
  exact he

theorem spin_point :
    ∃ c > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      c*t*Real.log (Real.log (Real.log t)) ≤ tD (lineDiffusion p .spin) t := by
  obtain ⟨_,_,_,_,hc,ha,hm,ht⟩ := moment_tests p hβ hu hh
  exact all_time p .spin hh hu hc ha hm ht

omit hh in
theorem physical_point (q : Channel)
    (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0) :
    ∃ c > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      c*t*Real.log (Real.log (Real.log t)) ≤ tD (lineDiffusion p q) t := by
  cases q with
  | spin => exact spin_point p hβ hu hf
  | charge =>
    let p' : Model := ⟨p.β,-p.U,p.h,p.μ⟩
    have he : lineDiffusion p' .spin = lineDiffusion p .charge := by
      simpa [p'] using lineDiffusion_shiba p'
    rw [← he]
    exact spin_point p' hβ (neg_ne_zero.mpr hu) hf

end Hubbard.Line.RingTest

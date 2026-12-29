module

public import Hubbard.LineCutBand
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Three differences of the Yangian profile

Global estimates also cover indices where a finite difference crosses an
end of the transition interval. The constants come from the continuous
derivatives of the fixed transition function.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line

private def stepR (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+h) - f x

private theorem hasDerivAt_stepR {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h x : ℝ) : HasDerivAt (stepR h f) (stepR h (deriv f) x) x :=
  (((hf (x+h)).hasDerivAt).comp_add_const x h).sub (hf x).hasDerivAt

private theorem diff_stepR {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ℝ) :
    Differentiable ℝ (stepR h f) :=
  fun x => (hasDerivAt_stepR hf h x).differentiableAt

private theorem deriv_stepR {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ℝ) :
    deriv (stepR h f) = stepR h (deriv f) :=
  funext fun x => (hasDerivAt_stepR hf h x).deriv

private theorem stepR_bound {f : ℝ → ℝ} {C : ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ x, ‖deriv f x‖ ≤ C) (h x : ℝ) :
    ‖stepR h f x‖ ≤ C * |h| := by
  simpa only [stepR, add_sub_cancel_left, Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf x) (fun x _ => hb x) (Set.mem_univ x) (Set.mem_univ (x+h))

private theorem compact_transition_deriv : HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := 1))
  intro x hx
  change deriv Real.smoothTransition x ≠ 0 at hx
  constructor
  · by_contra! hn
    have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (gt_mem_nhds hn).mono fun _ ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    exact hx (h.deriv_eq.trans (deriv_const _ _))
  · by_contra! hn
    have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      (lt_mem_nhds hn).mono fun _ ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)
    exact hx (h.deriv_eq.trans (deriv_const _ _))

private theorem transition_steps :
    ∃ C : ℝ, 0 < C ∧ ∀ a b x : ℝ,
      ‖stepR a Real.smoothTransition x‖ ≤ C * |a| ∧
      ‖stepR b (stepR a Real.smoothTransition) x‖ ≤ C * |a| * |b| ∧
      ‖stepR b (stepR b (stepR a Real.smoothTransition)) x‖ ≤ C * |a| * |b| * |b| := by
  let f : ℝ → ℝ := Real.smoothTransition
  have h0 : ContDiff ℝ 3 f := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) h0
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (n := 1) h1
  have hc : HasCompactSupport (deriv f) := compact_transition_deriv
  obtain ⟨C₁,hc₁⟩ := hc.exists_bound_of_continuous h1.continuous
  obtain ⟨C₂,hc₂⟩ := hc.deriv.exists_bound_of_continuous h2.continuous
  obtain ⟨C₃,hc₃⟩ := hc.deriv.deriv.exists_bound_of_continuous h2.continuous_deriv_one
  have d0 := h0.differentiable (by norm_num)
  have d1 := h1.differentiable (by norm_num)
  have d2 := h2.differentiable one_ne_zero
  let C := max 1 (max C₁ (max C₂ C₃))
  have h₁ : ∀ x, ‖deriv f x‖ ≤ C := fun x => (hc₁ x).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ C := fun x => (hc₂ x).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : ∀ x, ‖deriv (deriv (deriv f)) x‖ ≤ C := fun x => (hc₃ x).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left ..), fun a b x =>
    ⟨stepR_bound d0 h₁ a x, stepR_bound (diff_stepR d0 a) ?_ b x,
      stepR_bound (diff_stepR (diff_stepR d0 a) b) ?_ b x⟩⟩
  · rw [deriv_stepR d0]
    exact stepR_bound d1 h₂ a
  · rw [deriv_stepR (diff_stepR d0 a), deriv_stepR d0]
    apply stepR_bound (diff_stepR d1 a)
    rw [deriv_stepR d1]
    exact stepR_bound d2 h₃ a

variable {R : ℕ}

private theorem int_transition (hr : 0 < R) (m : ℤ) :
    Yangian.weightDiff (yangianCutoff R) m.toNat =
      -((stepR (-(R:ℝ)⁻¹) Real.smoothTransition (2-(m:ℝ)/R) : ℝ) : ℂ) := by
  have hr' : (0:ℝ) < R := by positivity
  rw [Yangian.weightDiff, stepR, Complex.ofReal_sub, neg_sub]
  by_cases hm : 0 ≤ m
  · rw [yangianCutoff, yangianCutoff, cutoffProfile, cutoffProfile]
    have em : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm
    push_cast
    rw [em, show 2 - ((m:ℝ)+1) / R = 2 - (m:ℝ)/R + -(R:ℝ)⁻¹ by ring]
  · have hs : m.toNat = 0 := by omega
    have h₁ : 1 ≤ 2 - (m:ℝ)/R := by
      have hn : (m:ℝ)/R ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (show m ≤ 0 by omega)) hr'.le
      linarith
    have h₂ : 1 ≤ 2 - (m:ℝ)/R + -(R:ℝ)⁻¹ := by
      have hi := inv_le_one_of_one_le₀ (show 1 ≤ (R:ℝ) by exact_mod_cast hr)
      linarith [div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (show m ≤ 0 by omega) : (m:ℝ) ≤ 0) hr'.le]
    rw [hs, yangianCutoff_one hr (by omega), yangianCutoff_one hr (by omega),
      Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂,
      Complex.ofReal_one]

private def cutArg (pos : Bool) (R : ℕ) (r : ℤ) : ℝ :=
  2 - ((if pos then r-1 else -r : ℤ) : ℝ)/R

private def stride (pos : Bool) (R : ℕ) : ℝ := if pos then -(R:ℝ)⁻¹ else (R:ℝ)⁻¹

private theorem cutArg_succ (pos : Bool) (R : ℕ) (r : ℤ) :
    cutArg pos R (r+1) = cutArg pos R r + stride pos R := by
  cases pos <;> simp [cutArg, stride] <;> ring

private theorem cutWeight_step (hr : 0 < R) (pos : Bool) (r : ℤ) :
    cutWeight pos R r =
      -((stepR (-(R:ℝ)⁻¹) Real.smoothTransition (cutArg pos R r) : ℝ) : ℂ) := by
  cases pos <;> exact int_transition hr _

theorem cutWeight_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 0 < R → ∀ (pos : Bool) (r : ℤ),
      ‖cutWeight pos R r‖ ≤ C / R ∧
      ‖forward (cutWeight pos R) r‖ ≤ C / (R:ℝ)^2 ∧
      ‖forward (forward (cutWeight pos R)) r‖ ≤ C / (R:ℝ)^3 := by
  obtain ⟨C,hc,hs⟩ := transition_steps
  refine ⟨C,hc,?_⟩
  intro R hr pos r
  have ha : |-(R:ℝ)⁻¹| = (R:ℝ)⁻¹ := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have hb : |stride pos R| = (R:ℝ)⁻¹ := by
    cases pos <;> simp only [stride, Bool.false_eq_true, ↓reduceIte, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)⁻¹)]
  have h := hs (-(R:ℝ)⁻¹) (stride pos R) (cutArg pos R r)
  rw [ha,hb] at h
  have he (x y : ℝ) : -(x:ℂ) - -(y:ℂ) = -((x-y:ℝ):ℂ) := by rw [Complex.ofReal_sub]; ring
  simp only [forward, cutWeight_step hr, cutArg_succ, he,
    norm_neg, Complex.norm_real]
  unfold stepR at h
  constructor
  · exact h.1.trans_eq (by ring)
  constructor
  · exact h.2.1.trans_eq (by ring)
  · exact h.2.2.trans_eq (by ring)

end Hubbard.Line

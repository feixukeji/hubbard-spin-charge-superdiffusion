module

public import Hubbard.OverlapProfile
public import Mathlib.Basic.Real.Sign

/-!
# The thermal overlap for arbitrary cutoff profiles and real scales

The cutoff may be any continuous real function with the prescribed plateau
and support. `⌈R⌉₊` is used only to truncate a finite sum of terms vanishing
for distances at least `2 R`. The weights use the real number `R`.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line.Overlap

def weights (θ : ℝ → ℝ) (R : ℝ) (i : ℕ) := θ (i/R)

def ordinary (p : Model) (θ : ℝ → ℝ) (R : ℝ) :=
  inner ℂ (lineCurrent p .spin 0)
    (yangianY p (fun i => (weights θ R i:ℂ)) (2*⌈R⌉₊))

def duhamel (p : Model) (θ : ℝ → ℝ) (R : ℝ) :=
  ∑' x : ℤ, limUnder atTop (fun n =>
    (boxDuhamel p (test p (weights θ R) ⌈R⌉₊) (currentAt .spin (-x)) 0 n).re)

theorem ceil_limit : Tendsto (fun R : ℝ => ⌈R⌉₊) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (n:ℝ)] with t ht
  exact_mod_cast ht.trans (Nat.le_ceil t)

variable (p : Model) {θ : ℝ → ℝ}

theorem profile_bound (hc : Continuous θ) (hz : ∀ x : ℝ, 2 ≤ x → θ x = 0) :
    ∃ B : ℝ, ∀ R : ℝ, 0 < R → ∀ i, |weights θ R i| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0,fun R hR i => ?_⟩
  rw [weights,← Real.norm_eq_abs]
  rcases le_total ((i:ℝ)/R) 2 with h|h
  · exact (hB _ ⟨by positivity,h⟩).trans (le_max_left ..)
  · rw [hz _ h,norm_zero]; exact le_max_right ..

theorem plateau (ho : ∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1) {R : ℝ} (hR : 0 < R)
    (i : ℕ) (hi : i < ⌈R⌉₊) : weights θ R i = 1 :=
  ho _ ⟨by positivity,(div_le_one hR).mpr (Nat.lt_ceil.mp hi).le⟩

theorem beyond_support (hz : ∀ x : ℝ, 2 ≤ x → θ x = 0) {R : ℝ} (hR : 0 < R)
    {i : ℕ} (hi : 2*⌈R⌉₊ ≤ i) : weights θ R i = 0 := by
  refine hz _ ((le_div_iff₀ hR).mpr ?_)
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil R) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by exact_mod_cast hi)

theorem ordinary_limit (hf : p.h = 0) (hu : p.U ≠ 0)
    (hc : Continuous θ) (ho : ∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1)
    (hz : ∀ x : ℝ, 2 ≤ x → θ x = 0) :
    Tendsto (ordinary p θ) atTop (𝓝 (ordinaryEdge p : ℂ)) := by
  obtain ⟨B,hB⟩ := profile_bound hc hz
  have hd : Tendsto (fun R : ℝ => ordinary p θ R -
      inner ℂ (lineCurrent p .spin 0) (cutY p ⌈R⌉₊)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((bound_limit p B).comp ceil_limit)
    filter_upwards [ceil_limit.eventually_ge_atTop 36,eventually_gt_atTop (0:ℝ)] with R hn hR
    have h := pairing_bound p hn (plateau ho hR) (hB R hR) 0
    rw [mul_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,Real.exp_zero,one_mul,pairing_real,
      pairing_real,modeFlow_zero,modeFlow_zero] at h
    exact h
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hd.add ((cutY_ordinary_limit p hf hu).comp ceil_limit)

theorem duhamel_limit (hβ : 0 < p.β) (hf : p.h = 0) (hu : p.U ≠ 0)
    (hc : Continuous θ) (ho : ∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1)
    (hz : ∀ x : ℝ, 2 ≤ x → θ x = 0) :
    Tendsto (duhamel p θ) atTop (𝓝 (ordinaryEdge p)) := by
  obtain ⟨B,hB⟩ := profile_bound hc hz
  have hd : Tendsto (fun R : ℝ => duhamel p θ R - cutY_duhamel p ⌈R⌉₊) atTop (𝓝 0) := by
    have ht := ((bound_limit p B).comp ceil_limit).const_mul (Real.exp ((speed*p.β)^2))
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [ceil_limit.eventually_ge_atTop 36,eventually_gt_atTop (0:ℝ)] with R hn hR
    have ha := test_local p (weights θ R) ⌈R⌉₊
    rw [Real.norm_eq_abs,duhamel,(hasSum_boxDuhamel p .spin hβ ha 0).tsum_eq]
    exact strip_diff p hβ (currentAt_local .spin 0) ha (cutYAt_local p ⌈R⌉₊)
      (star_currentOp .spin 0) (test_self p _ _) (cutYAt_self p _) speed
      (pairing_bound p hn (plateau ho hR) (hB R hR))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hd.add ((cutY_duhamel_limit p hβ hf hu).comp ceil_limit)

/-- Lemma 1.2 with a common, signed, explicitly bounded limit. -/
theorem overlap (hβ : 0 < p.β) (hf : p.h = 0) (hu : p.U ≠ 0) :
    ∃ b : ℝ, Tendsto (edgeResponse p) atTop (𝓝 (halfResponse p)) ∧
      (b:ℂ) = 2 / (p.U:ℂ) * halfResponse p ∧
      Real.exp (-2*p.β) / (2 * |p.U| * (1 + Real.exp (-p.β*p.U/2) * Real.cosh (p.β*p.μ))) ≤
        Real.sign p.U * b ∧
      ∀ θ : ℝ → ℝ, Continuous θ → (∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1) →
        (∀ x : ℝ, 2 ≤ x → θ x = 0) →
        Tendsto (ordinary p θ) atTop (𝓝 (b:ℂ)) ∧
        Tendsto (fun R => (ordinary p θ R).re) atTop (𝓝 b) ∧
        Tendsto (duhamel p θ) atTop (𝓝 b) := by
  refine ⟨ordinaryEdge p,edgeResponse_limit p hf,ordinaryEdge_eq p hf,?_,?_⟩
  · refine (ordinaryEdge_lower p hβ.le hf hu).trans_eq ?_
    have h := ordinaryEdge_sign p hβ.le hf hu
    rcases mul_pos_iff.mp h with ⟨hp,he⟩|⟨hp,he⟩
    · rw [Real.sign_of_pos hp,one_mul,abs_of_pos he]
    · rw [Real.sign_of_neg hp,neg_one_mul,abs_of_neg he]
  · intro θ hc ho hz
    have h := ordinary_limit p hf hu hc ho hz
    exact ⟨h,(Complex.continuous_re.tendsto _).comp h,duhamel_limit p hβ hf hu hc ho hz⟩

end Hubbard.Line.Overlap

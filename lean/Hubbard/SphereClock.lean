module

public import Hubbard.SphereIncrementCalc
public import Hubbard.TraceMultiLaw

/-! # Passing from independent increments to derivatives of expectations -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
namespace Hubbard.Sphere
open TraceBrownian

abbrev Clock (T : ℝ) := Set.Icc (0:ℝ) T × Size
def time {T : ℝ} (s : Clock T) : ℝ := s.1.val
def scale {T : ℝ} (s : Clock T) : Size := s.2
def delta {T : ℝ} (s : Clock T) : ℝ := s.2.val^2

theorem time_nonneg {T : ℝ} (s : Clock T) : 0 ≤ time s := s.1.property.1
theorem time_le {T : ℝ} (s : Clock T) : time s ≤ T := s.1.property.2
theorem delta_nonneg {T : ℝ} (s : Clock T) : 0 ≤ delta s := sq_nonneg _
theorem delta_le {T : ℝ} (s : Clock T) : delta s ≤ 1 :=
  pow_le_one₀ s.2.property.1.le s.2.property.2

def Drift (f b : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ T → s < t → t ≤ s+1 →
    |b s| ≤ C ∧ |slope f s t - b s| ≤ Real.sqrt (t-s)*C

variable {f b : ℝ → ℝ}

theorem drift_of_increment {F : ℝ → ℝ → Ω × Ω → ℝ} {x d : ℝ → Ω → ℝ}
    {v : ℝ → Ω → Direction}
    (h : ∀ T : ℝ, 0 ≤ T →
      Increment scale (fun s : Clock T => F (time s) (delta s)) (fun s => x (time s))
        (fun s => v (time s)) (fun s => d (time s)))
    (he : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ w, F s t w ∂joint) = f (s+t))
    (hx : ∀ s, 0 ≤ s → (∫ w, x s w ∂prob) = f s)
    (hd : ∀ s, 0 ≤ s → (∫ w, d s w ∂prob) = b s) : Drift f b := by
  intro T hT
  obtain ⟨C,hc,h'⟩ := (h T hT).estimate
  obtain ⟨Q,hQ,heQ⟩ := h T hT
  obtain ⟨B,hb,hB⟩ := hQ.2.2.1.integral_le
  refine ⟨max B C,hb.trans (le_max_left ..),?_⟩
  intro s t hs hs' hst ht
  have hpos := sub_pos.mpr hst
  let a := Real.sqrt (t-s)
  have ha : 0 < a := Real.sqrt_pos.mpr hpos
  have ha' : a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have heq : a^2 = t-s := Real.sq_sqrt hpos.le
  let i : Clock T := (⟨s,hs,hs'⟩,⟨a,ha,ha'⟩)
  constructor
  · have hu := hB i
    rw [integral_prod _ (hQ.2.2.1.integrable i),integral_congr_ae (heQ i)] at hu
    change ‖∫ w, d s w ∂prob‖ ≤ B at hu
    rw [hd _ hs] at hu
    exact hu.trans (le_max_left ..)
  · have hu := h' i
    change |(∫ w, F s (a^2) w ∂joint) -
      ((∫ w, x s w ∂prob) + a^2 * (∫ w, d s w ∂prob))| ≤ a^3*C at hu
    rw [he s _ hs (sq_nonneg _),hx _ hs,hd _ hs,heq,add_sub_cancel] at hu
    rw [slope_def_field,div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    rw [show f t - f s - (t-s)*b s = f t - (f s+(t-s)*b s) by ring]
    refine hu.trans ?_
    change a^3*C ≤ a*max B C*(t-s)
    rw [← heq,show a*max B C*a^2 = a^3*max B C by ring]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

namespace Drift

theorem local_bound (h : Drift f b) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[Set.Ici 0 \ {s}] s,
      |b (min s t)| ≤ C ∧ |slope f s t - b (min s t)| ≤ Real.sqrt |t-s| * C := by
  obtain ⟨C,hc,hC⟩ := h s hs
  refine ⟨C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (by linarith : s-1 < s) (by linarith : s < s+1))] with t ht ht'
  have ht₀ : 0 ≤ t := ht.1
  have hne : t ≠ s := ht.2
  rcases lt_or_gt_of_ne hne with h' | h'
  · rw [min_eq_right h'.le,abs_sub_comm t s,abs_of_pos (sub_pos.mpr h'),slope_comm]
    exact hC t s ht₀ h'.le h' (by linarith [ht'.1])
  · rw [min_eq_left h'.le,abs_of_pos (sub_pos.mpr h')]
    exact hC s t hs le_rfl h' ht'.2.le

theorem continuous (h : Drift f b) : ContinuousOn f (Set.Ici 0) := by
  intro s hs
  obtain ⟨C,hc,hC⟩ := h.local_bound hs
  have ht : Tendsto (fun t : ℝ => |t-s| * (Real.sqrt |t-s| * C+C)) (𝓝[Set.Ici 0] s) (𝓝 0) := by
    have hu : Continuous (fun t : ℝ => |t-s| * (Real.sqrt |t-s| * C+C)) := by fun_prop
    simpa using (hu.continuousWithinAt (s := Set.Ici 0) (x := s)).tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ ht)
  rw [eventually_nhdsWithin_iff] at hC ⊢
  filter_upwards [hC] with t h' ht
  by_cases he : t=s
  · simp [he]
  have hh := h' ⟨ht,he⟩
  have hv := (abs_sub_le (slope f s t) (b (min s t)) 0).trans
    (add_le_add hh.2 (show |b (min s t) - 0| ≤ C by simpa using hh.1))
  rw [sub_zero,slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he)),
    mul_comm] at hv
  simpa [Real.norm_eq_abs] using hv

theorem derivative (h : Drift f b) (hb : ContinuousOn b (Set.Ici 0))
    {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt f (b s) (Set.Ici 0) s := by
  obtain ⟨C,_,hC⟩ := h.local_bound hs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Tendsto (fun t : ℝ => Real.sqrt |t-s| * C) (𝓝[Set.Ici 0 \ {s}] s) (𝓝 0) := by
    have hu : Continuous (fun t : ℝ => Real.sqrt |t-s| * C) := by fun_prop
    simpa using (hu.continuousWithinAt (s := Set.Ici 0 \ {s}) (x := s)).tendsto
  have hm : Tendsto (fun t => min s t) (𝓝[Set.Ici 0 \ {s}] s) (𝓝[Set.Ici 0] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hu : Continuous (fun t => min s t) := continuous_const.min continuous_id
      simpa using (hu.continuousWithinAt (s := Set.Ici 0 \ {s}) (x := s)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact le_min hs ht.1
  have hg : Tendsto (fun t => b (min s t)) (𝓝[Set.Ici 0 \ {s}] s) (𝓝 (b s)) :=
    (hb s hs).tendsto.comp hm
  have hu : Tendsto (fun t => slope f s t - b (min s t)) (𝓝[Set.Ici 0 \ {s}] s) (𝓝 0) :=
    squeeze_zero_norm' (hC.mono fun _ h' => h'.2) ht
  simpa using hu.add hg

end Drift
end Hubbard.Sphere

module

public import Hubbard.AbelConductivity

/-!
# Low frequency mass of the regular Kubo measure

Outside the interval of radius 2ε the Lorentz kernel at scale ε is bounded
by four fifths of the kernel at scale 2ε. Iterating this estimate only as
far as the fixed outer scale gives a uniform bound under linear mass growth.
The argument does not require absolute continuity or the absence of a Drude
atom in the original spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

/-- The regular part of the dissipative Kubo measure with the normalization
of equation (kubo). The atom at zero is removed before broadening. -/
def regularConductivityMeasure (β a : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.pi * β * a^2) •
    (duhamelMeasure β ν).restrict ({0} : Set ℝ)ᶜ

instance regularConductivityMeasure_finite (β a : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (regularConductivityMeasure β a ν) := by
  constructor
  rw [regularConductivityMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

@[simp] theorem regularConductivityMeasure_zero (β a : ℝ) (ν : Measure ℝ) :
    regularConductivityMeasure β a ν {0} = 0 := by
  simp [regularConductivityMeasure, Measure.restrict_apply]

theorem regularConductivity_eq_integral {β : ℝ} (hβ : 0 < β) (a : ℝ)
    (ν : Measure ℝ) (ε : ℝ) :
    regularConductivity β a ν ε =
      (1 / Real.pi) * ∫ ω, lorentz ε ω ∂regularConductivityMeasure β a ν := by
  rw [regularConductivityMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, regularConductivity]
  field_simp [Real.pi_ne_zero]

private theorem lorentz_double {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    lorentz ε ω ≤
      (Set.Icc (-(2 * ε)) (2 * ε)).indicator (fun _ => 1 / ε) ω +
      4 / 5 * lorentz (2 * ε) ω := by
  by_cases hω : ω ∈ Set.Icc (-(2 * ε)) (2 * ε)
  · rw [Set.indicator_of_mem hω]
    exact (lorentz_bounds hε ω).2.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (lorentz_bounds (by positivity) ω).1.le))
  rw [Set.indicator_of_notMem hω, zero_add]
  have hw : 4 * ε^2 ≤ ω^2 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
    rcases hω with h | h <;> nlinarith
  unfold lorentz
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw hε.le]

theorem integral_lorentz_double (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, lorentz ε ω ∂μ) ≤
      μ.real (Set.Icc (-(2 * ε)) (2 * ε)) / ε +
      4 / 5 * ∫ ω, lorentz (2 * ε) ω ∂μ := by
  have hi := (integrable_const (μ := μ) (1 / ε)).indicator
    (measurableSet_Icc (a := -(2 * ε)) (b := 2 * ε))
  have hj := (integrable_lorentz (show 0 < 2 * ε by positivity) μ).const_mul (4 / 5 : ℝ)
  apply (integral_mono (integrable_lorentz hε μ) (hi.add hj) (lorentz_double hε)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, integral_const_mul]
  exact le_of_eq (by ring)

/-- A linear mass bound on an arbitrary neighborhood of zero controls the
entire family of Lorentz integrals. -/
theorem integral_lorentz_bound_of_mass (μ : Measure ℝ) [IsFiniteMeasure μ]
    {C δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ r : ℝ, 0 < r → r < δ → μ.real (Set.Icc (-r) r) ≤ C * r)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, lorentz ε ω ∂μ) ≤ 10 * |C| + 2 * μ.real Set.univ / δ := by
  have htail {t : ℝ} (ht : 0 < t) (hd : δ ≤ 2 * t) :
      (∫ ω, lorentz t ω ∂μ) ≤ 10 * |C| + 2 * μ.real Set.univ / δ := by
    apply (integral_mono (integrable_lorentz ht μ) (integrable_const (1 / t))
      (fun ω => (lorentz_bounds ht ω).2)).trans
    rw [integral_const, smul_eq_mul, ← mul_div_assoc, mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_le_div_iff₀ ht hδ]
    nlinarith [mul_le_mul_of_nonneg_left hd (measureReal_nonneg (μ := μ) (s := Set.univ))]
  have aux (n : ℕ) : ∀ t : ℝ, 0 < t → δ ≤ 2^n * (2 * t) →
      (∫ ω, lorentz t ω ∂μ) ≤ 10 * |C| + 2 * μ.real Set.univ / δ := by
    induction n with
    | zero =>
      intro t ht hd
      exact htail ht (by simpa using hd)
    | succ n ih =>
      intro t ht hd
      by_cases h : δ ≤ 2 * t
      · exact htail ht h
      have h2 : 0 < 2 * t := by positivity
      have he := ih (2 * t) h2 (by rw [pow_succ] at hd; linarith)
      have hc : μ.real (Set.Icc (-(2 * t)) (2 * t)) / t ≤ 2 * |C| := by
        rw [div_le_iff₀ ht]
        refine (hm _ h2 (lt_of_not_ge h)).trans ?_
        linarith [mul_le_mul_of_nonneg_right (le_abs_self C) ht.le]
      apply (integral_lorentz_double μ ht).trans
      linarith [show 0 ≤ 2 * μ.real Set.univ / δ from
        div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) hδ.le]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ / (2 * ε)) (by norm_num : (1 : ℝ) < 2)
  exact aux n ε hε ((div_lt_iff₀ (by positivity)).mp hn).le

section

variable {β a : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] (hβ : 0 < β)
  (hlower : ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    c * ε ^ (-(1/5) : ℝ) ≤ regularConductivity β a ν ε)

include hβ hlower

/-- At arbitrarily small positive radii the regular spectral mass exceeds
any prescribed linear bound. -/
theorem regularConductivity_mass_lower (C δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧
      C * r < (regularConductivityMeasure β a ν).real (Set.Icc (-r) r) := by
  by_contra! hm
  obtain ⟨c, hc, hb⟩ := hlower
  have hp : Tendsto (fun ε : ℝ => ε ^ (-(1/5) : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  let μ := regularConductivityMeasure β a ν
  have he := (hp.const_mul_atTop hc).eventually_gt_atTop
    (1 / Real.pi * (10 * |C| + 2 * μ.real Set.univ / δ))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, he', hb'⟩ := (hpos.and (he.and hb)).exists
  rw [regularConductivity_eq_integral hβ] at hb'
  exact he'.not_ge (hb'.trans (mul_le_mul_of_nonneg_left
    (integral_lorentz_bound_of_mass μ hδ hm hε) (by positivity)))

/-- Even the symmetric average mass per unit frequency cannot have a
finite limit at zero. -/
theorem regularConductivity_no_finite_average (l : ℝ) :
    ¬ Tendsto (fun r : ℝ => (regularConductivityMeasure β a ν).real
      (Set.Icc (-r) r) / (2 * r)) (𝓝[>] 0) (𝓝 l) := by
  intro h
  obtain ⟨δ, hδ, hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (gt_mem_nhds (show l < l + 1 by linarith)))
  obtain ⟨r, hr, hd, he⟩ := regularConductivity_mass_lower hβ hlower (2 * (l + 1)) δ hδ
  have hu : (regularConductivityMeasure β a ν).real (Set.Icc (-r) r) / (2 * r) < l + 1 :=
    hm (show r ∈ Set.Ioo (0 : ℝ) δ from ⟨hr, hd⟩)
  rw [div_lt_iff₀ (by positivity)] at hu
  linarith

/-- A density having a finite punctured limit at zero cannot give even
the masses of all sufficiently small centered intervals. No regularity of
the measure away from zero is assumed. -/
theorem regularConductivity_no_finite_density (f : ℝ → ℝ) (l : ℝ)
    (hf : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 l)) :
    ¬ ∀ᶠ r in 𝓝[>] (0 : ℝ), (regularConductivityMeasure β a ν).real
      (Set.Icc (-r) r) = ∫ x in Set.Icc (-r) r, f x := by
  intro hm
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  obtain ⟨u, hu, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf 1 one_pos
  let M := |f 0| + |l| + 1
  obtain ⟨r, hr, hr', he⟩ := regularConductivity_mass_lower hβ hlower (2 * M)
    (min δ u) (lt_min hδ hu)
  obtain ⟨hrd, hru⟩ := lt_min_iff.mp hr'
  have hbox (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : ‖f x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    unfold M
    by_cases h0 : x = 0
    · rw [h0]
      linarith [abs_nonneg l]
    have hy := hlim (show x ∈ ({0} : Set ℝ)ᶜ from h0) (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hx).trans_lt hru)
    rw [Real.dist_eq] at hy
    linarith [abs_sub_abs_le_abs_sub (f x) l, abs_nonneg (f 0)]
  have hi := norm_setIntegral_le_of_norm_le_const
    (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))) hbox
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le (by linarith : -r ≤ r)] at hi
  have hm' : (regularConductivityMeasure β a ν).real (Set.Icc (-r) r) =
      ∫ x in Set.Icc (-r) r, f x := hd (show r ∈ Set.Ioo (0 : ℝ) δ from ⟨hr, hrd⟩)
  rw [hm'] at he
  linarith [le_abs_self (∫ x in Set.Icc (-r) r, f x)]

end

end Hubbard

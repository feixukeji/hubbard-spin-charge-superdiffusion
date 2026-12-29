module

public import Hubbard.CubicOrderedKernel

/-!
# Support and regularity through the boundaries of the order chambers

Two coincident coordinates have an entire open neighbourhood on which
the layer vanishes. Thus no derivatives of the chamber indicator occur.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Hubbard.Line.Cubic

section JetGerms

variable {ι : Type} [DecidableEq ι] {x : ι → ℝ} {f g : (ι → ℝ) → ℝ}

theorem jet_congr_nhds (w : List ι) (h : f =ᶠ[𝓝 x] g) :
    jet w f =ᶠ[𝓝 x] jet w g := by
  induction w generalizing f g with
  | nil => exact h
  | cons i w ih =>
    apply ih (f := partialAt i f) (g := partialAt i g)
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [partialAt, hy]

theorem jet_zero_germ (w : List ι) (h : f =ᶠ[𝓝 x] 0) : jet w f x = 0 := by
  rw [(jet_congr_nhds w h).self_of_nhds]
  by_cases hw : w = []
  · subst w; rfl
  · rw [show jet w (0 : (ι → ℝ) → ℝ) = 0 from jet_const w 0 hw]
    rfl

theorem jet_closed_support {s : Set (ι → ℝ)} (hs : IsClosed s)
    (hf : ∀ y, f y ≠ 0 → y ∈ s) {w : List ι} (h : jet w f x ≠ 0) : x ∈ s := by
  by_contra hx
  apply h
  apply jet_zero_germ
  filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
  exact of_not_not (fun h => hy (hf y h))

end JetGerms

variable {ℓ : ℝ} {x : Triple} {lead : Bool} {σ : TripleOrder} {n : ℕ}

theorem diameter_continuous : Continuous fun x : Triple => diameter (x 0) (x 1) (x 2) := by
  unfold diameter
  fun_prop

theorem minGap_continuous : Continuous fun x : Triple => minGap (x 0) (x 1) (x 2) := by
  unfold minGap
  fun_prop

theorem phiTriple_zero (hℓ : 0 < ℓ) (h : 2*ℓ ≤ diameter (x 0) (x 1) (x 2)) :
    phiTriple ℓ x = 0 := by
  have he (u : ℝ) (hu : 2*ℓ ≤ |u|) : gevreyCutoff (u/ℓ) = 0 := by
    apply gevreyCutoff_cutoff.outside
    rwa [abs_div,abs_of_pos hℓ,le_div_iff₀ hℓ]
  simp only [diameter, le_max_iff] at h
  rcases h with (h | h) | h <;> simp [phiTriple,coordCut,he _ h]

theorem phiTriple_one (hℓ : 0 < ℓ) (h : diameter (x 0) (x 1) (x 2) ≤ ℓ) :
    phiTriple ℓ x = 1 := by
  have he (u : ℝ) (hu : |u| ≤ ℓ) : gevreyCutoff (u/ℓ) = 1 := by
    apply gevreyCutoff_cutoff.plateau
    rwa [abs_div,abs_of_pos hℓ,div_le_iff₀ hℓ,one_mul]
  simp only [diameter, max_le_iff] at h
  simp [phiTriple,coordCut,he _ h.1.1, he _ h.1.2, he _ h.2]

theorem leadingFactor_support (hℓ : 0 < ℓ) (h : leadingFactor lead ℓ x ≠ 0) :
    diameter (x 0) (x 1) (x 2) ≤ 2*ℓ ∧
    (lead = true → ℓ ≤ diameter (x 0) (x 1) (x 2)) := by
  constructor
  · by_contra! hx
    have he : phiTriple ℓ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const diameter_continuous).mem_nhds hx] with y hy
      exact phiTriple_zero (x := y) hℓ (le_of_lt hy)
    apply h
    cases lead
    · exact he.self_of_nhds
    · exact jet_zero_germ [0] he
  · rintro rfl
    by_contra! hx
    have he : phiTriple ℓ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt diameter_continuous continuous_const).mem_nhds hx] with y hy
      exact phiTriple_one (x := y) hℓ (le_of_lt hy)
    apply h
    change jet [0] (phiTriple ℓ) x = 0
    rw [(jet_congr_nhds [0] he).self_of_nhds, jet_const [0] 1 (by simp)]
    rfl

theorem orderedKernel_support {w : List (Fin 3)} (hℓ : 0 < ℓ)
    (h : jet w (orderedKernel lead σ ℓ n) x ≠ 0) :
    diameter (x 0) (x 1) (x 2) ≤ 2*ℓ ∧
    dyadic ℓ n ≤ minGap (x 0) (x 1) (x 2) ∧
    minGap (x 0) (x 1) (x 2) ≤ 4 * dyadic ℓ n ∧
    (lead = true → ℓ ≤ diameter (x 0) (x 1) (x 2)) := by
  have H (y : Triple) (hy : orderedKernel lead σ ℓ n y ≠ 0) :
      diameter (y 0) (y 1) (y 2) ≤ 2*ℓ ∧
      dyadic ℓ n ≤ minGap (y 0) (y 1) (y 2) ∧
      minGap (y 0) (y 1) (y 2) ≤ 4 * dyadic ℓ n ∧
      (lead = true → ℓ ≤ diameter (y 0) (y 1) (y 2)) := by
    unfold orderedKernel at hy
    split at hy
    · rw [fullKernel,Pi.mul_apply] at hy
      obtain ⟨hl,hr⟩ := leadingFactor_support hℓ (left_ne_zero_of_mul hy)
      obtain ⟨ha,hb⟩ := layer_support gevreyCutoff_cutoff hℓ
        (show layer gevreyCutoff ℓ n (y 0) (y 1) (y 2) ≠ 0 from right_ne_zero_of_mul hy)
      exact ⟨hl,ha.le,hb.le,hr⟩
    · exact (hy rfl).elim
  refine ⟨jet_closed_support (isClosed_le diameter_continuous continuous_const)
      (fun y hy => (H y hy).1) h,
    jet_closed_support (isClosed_le continuous_const minGap_continuous)
      (fun y hy => (H y hy).2.1) h,
    jet_closed_support (isClosed_le minGap_continuous continuous_const)
      (fun y hy => (H y hy).2.2.1) h,fun hlead => ?_⟩
  exact jet_closed_support (isClosed_le continuous_const diameter_continuous)
    (fun y hy => (H y hy).2.2.2 hlead) h

theorem minGap_le_pair (x : Triple) (i j : Fin 3) (hij : i ≠ j) :
    minGap (x 0) (x 1) (x 2) ≤ |x i - x j| := by
  fin_cases i <;> fin_cases j <;> simp_all [minGap, min_le_iff, abs_sub_comm]
    <;> exact Or.inl (Or.inl (abs_sub_comm _ _).le)

theorem orderedKernel_germ (lead : Bool) (σ : TripleOrder) (hℓ : 0 < ℓ) (n : ℕ)
    (x : Triple) :
    orderedKernel lead σ ℓ n =ᶠ[𝓝 x] fullKernel lead ℓ n ∨
    orderedKernel lead σ ℓ n =ᶠ[𝓝 x] 0 := by
  by_cases hs : minGap (x 0) (x 1) (x 2) < dyadic ℓ n
  · right
    filter_upwards [(isOpen_lt minGap_continuous continuous_const).mem_nhds hs] with y hy
    exact of_not_not (fun h => (not_le_of_gt hy)
      (orderedKernel_support (w := []) (x := y) hℓ h).2.1)
  have hne (i j : Fin 3) (hij : i ≠ j) : x (σ i) ≠ x (σ j) := by
    intro h
    have hh := minGap_le_pair x _ _ (σ.injective.ne hij)
    rw [h,sub_self,abs_zero] at hh
    exact hs (hh.trans_lt (dyadic_pos hℓ n))
  have he (i j : Fin 3) (hij : x i < x j) : ∀ᶠ y in 𝓝 x, y i < y j :=
    (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds hij
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with ha | ha
  · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with hb | hb
    · left
      filter_upwards [he _ _ ha,he _ _ hb] with y hy hz
      exact ite_eq_left ⟨hy,hz⟩
    · right
      filter_upwards [he _ _ hb] with y hy
      exact ite_eq_right (fun h => (not_lt_of_gt hy) h.2)
  · right
    filter_upwards [he _ _ ha] with y hy
    exact ite_eq_right (fun h => (not_lt_of_gt hy) h.1)

theorem coordCut_smooth (ℓ : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (coordCut ℓ i j) := by
  exact gevreyCutoff_smooth.comp (f := fun x : Triple => (x j - x i) / ℓ) (by fun_prop)

theorem phiTriple_smooth (ℓ : ℝ) : ContDiff ℝ ∞ (phiTriple ℓ) :=
  ((coordCut_smooth ℓ 0 1).mul (coordCut_smooth ℓ 0 2)).mul (coordCut_smooth ℓ 1 2)

theorem layerTriple_smooth (ℓ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (layerTriple ℓ n) := by
  have hz (a : ℝ) :
      ContDiff ℝ ∞ (fun x : Triple => zeta gevreyCutoff a (x 0) (x 1) (x 2)) :=
    ((contDiff_const.sub (coordCut_smooth a 0 1)).mul
      (contDiff_const.sub (coordCut_smooth a 0 2))).mul
      (contDiff_const.sub (coordCut_smooth a 1 2))
  exact (hz _).sub (hz _)

theorem fullKernel_smooth (lead : Bool) (ℓ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fullKernel lead ℓ n) := by
  apply ContDiff.mul _ (layerTriple_smooth ℓ n)
  cases lead
  · exact phiTriple_smooth ℓ
  · exact partialAt_smooth (phiTriple_smooth ℓ) 0

theorem orderedKernel_smooth (lead : Bool) (σ : TripleOrder) (hℓ : 0 < ℓ) (n : ℕ) :
    ContDiff ℝ ∞ (orderedKernel lead σ ℓ n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases orderedKernel_germ lead σ hℓ n x with h | h
  · exact (fullKernel_smooth lead ℓ n).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

end Hubbard.Line.Cubic

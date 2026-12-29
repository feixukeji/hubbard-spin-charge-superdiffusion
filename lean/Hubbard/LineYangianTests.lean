module

public import Hubbard.YangianOverlapIdentity
public import Hubbard.LineYangianNorm
public import Hubbard.CurrentScaleTests
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Testing the actual current against a smooth Yangian cutoff

All operators below are elements of the zero-momentum completion of the
Hubbard chain. We multiply the test by U so the lower bound is positive
for either sign of the interaction.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line

variable (p : Model) {R : ℕ} {η : ℝ}

theorem lineCurrent_spin_ne_zero (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    lineCurrent p .spin 0 ≠ 0 := by
  intro hz
  have h := tendsto_cutY_overlap p
  simp only [hz, inner_zero_left] at h
  exact cutY_overlap_ne_zero p hβ hf hU (tendsto_nhds_unique h tendsto_const_nhds)

def signedCut (R : ℕ) : LineHilbert p := p.U • cutY p R

def overlapFloor : ℝ := p.U * ordinaryEdge p / 4

theorem overlapFloor_pos (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    0 < overlapFloor p := div_pos (ordinaryEdge_sign p hβ hf hU) (by norm_num)

theorem norm_signedCut (hr : 0 < R) :
    ‖signedCut p R‖ ≤ |p.U| * cutYBound p * Real.sqrt R := by
  rw [signedCut, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_cutY p hr) (abs_nonneg _)

theorem cutY_drift (hf : p.h = 0) (hU : p.U ≠ 0) (hr : 36 ≤ R) {s : ℝ}
    (hs : 96 * (8 * Real.exp 1 * |s|) ≤ (R:ℝ)) :
    |inner ℝ ((yangianFlow p).U s (cutY p R)) (lineCurrent p .spin 0) -
      inner ℝ (cutY p R) (lineCurrent p .spin 0)| ≤
      bandRate p ^ R * bandMass p * 1040 * |s| := by
  apply (cutY_generator p hf hU (by omega : 0 < R)).drift
  intro t ht
  rw [real_inner_comm, real_inner_eq_re_inner ℂ]
  have he : |t| ≤ |s| := by
    rcases Set.mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
      exact neg_le_neg h.1
  exact (Complex.abs_re_le_norm _).trans (current_cutDY p hr
    ((by gcongr : 96 * (8 * Real.exp 1 * |t|) ≤ 96 * (8 * Real.exp 1 * |s|)).trans hs))

theorem signedCut_overlap (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    (hη : 96 * (8 * Real.exp 1 * η) ≤ 1) :
    ∀ᶠ R : ℕ in atTop, ∀ s : ℝ, |s| ≤ η * R →
      2 * overlapFloor p ≤ inner ℝ ((yangianFlow p).U s (signedCut p R))
        (lineCurrent p .spin 0) := by
  have hb := overlapFloor_pos p hβ hf hU
  have ht := (cutY_symmetrised_limit p hf hU).const_mul p.U
  have h₀ : 3 * overlapFloor p < p.U * ordinaryEdge p := by unfold overlapFloor at *; linarith
  have hd := (tendsto_self_mul_const_pow_of_lt_one (bandRate_pos p).le
    (bandRate_lt_one p)).mul_const (|p.U| * bandMass p * 1040 * η)
  rw [zero_mul] at hd
  filter_upwards [eventually_ge_atTop 36, ht.eventually (lt_mem_nhds h₀),
    hd.eventually (gt_mem_nhds hb)] with R hr h₁ h₂
  intro s hs
  have hm := bandMass_pos p
  have hp := bandRate_pos p
  have hs' : 96 * (8 * Real.exp 1 * |s|) ≤ (R:ℝ) := calc
    _ ≤ 96 * (8 * Real.exp 1 * (η * R)) := by gcongr
    _ = 96 * (8 * Real.exp 1 * η) * R := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) hη
  have herr : |p.U * (inner ℝ ((yangianFlow p).U s (cutY p R)) (lineCurrent p .spin 0) -
      inner ℝ (cutY p R) (lineCurrent p .spin 0))| ≤ overlapFloor p := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (cutY_drift p hf hU hr hs') (abs_nonneg _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ bandRate p ^ R * bandMass p * 1040))
      (abs_nonneg _)) ?_
    exact le_trans (le_of_eq (by ring)) (le_of_lt h₂)
  change 3 * overlapFloor p < p.U * inner ℝ (lineCurrent p .spin 0) (cutY p R) at h₁
  rw [real_inner_comm] at h₁
  rw [signedCut, map_smul, real_inner_smul_left]
  linarith [(abs_le.mp herr).1]

theorem Estar_spin_pos (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    {T : ℝ} (hT : 0 < T) : 0 < Estar (diffusion (lineCurrent p .spin)) T := by
  let η := (96 * (8 * Real.exp 1))⁻¹
  have he : 0 < η := by unfold η; positivity
  have he' : 96 * (8 * Real.exp 1 * η) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_inv_cancel₀ (by positivity : (96 * (8 * Real.exp 1)) ≠ 0)).le
  obtain ⟨R,hr,hs,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((signedCut_overlap p hβ hf hU he').and
      (eventually_ge_atTop ⌈T/η⌉₊))).exists
  have hR : T ≤ η * R := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (by exact_mod_cast ht))
  have hb := overlapFloor_pos p hβ hf hU
  have hc := mul_pos (abs_pos.mpr hU) (cutYBound_pos p)
  have h := (lineCurrent_orbit p .spin).test_bound (by positivity : 0 < 2 * overlapFloor p)
    hc (Nat.cast_nonneg _) hT.le (norm_signedCut p hr) (fun s hs' => by
      rw [(yangianFlow p).move_current]
      exact hs _ (by rw [abs_neg, abs_of_nonneg hs'.1]; exact hs'.2.trans hR))
  have hpos : 0 < (R:ℝ) * tD (diffusion (lineCurrent p .spin)) T :=
    lt_of_lt_of_le (by positivity) h
  exact lt_of_lt_of_le (pos_of_mul_pos_right hpos (Nat.cast_nonneg _))
    ((lineCurrent_orbit p .spin).motion.le_Estar hT.le le_rfl)

/-- The endpoint estimate at one fixed fraction of the
cutoff. This statement contains no choice of testing vectors. -/
def IncrementBound : Prop :=
  ∃ η : ℝ, 0 < η ∧ 96 * (8 * Real.exp 1 * η) ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ R : ℕ in atTop, ‖modeFlow p 0 (η * R) (cutY p R) - cutY p R‖ * Real.sqrt R ≤
      C * Real.sqrt (Estar (diffusion (lineCurrent p .spin)) R)

theorem signedCut_bounds (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    (he : 96 * (8 * Real.exp 1 * η) ≤ 1) {C : ℝ}
    (hi : ∀ᶠ R : ℕ in atTop, ‖modeFlow p 0 (η * R) (cutY p R) - cutY p R‖ * Real.sqrt R ≤
      C * Real.sqrt (Estar (diffusion (lineCurrent p .spin)) R)) :
    ∀ᶠ R : ℕ in atTop, ScaleBounds (yangianFlow p) η (overlapFloor p)
      (|p.U| * max (cutYBound p) C) R (signedCut p R) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), signedCut_overlap p hβ hf hU he, hi]
    with R hr ho hR
  refine ⟨continuous_modeFlow p 0 _, (norm_signedCut p hr).trans ?_, ho, ?_⟩
  · gcongr
    exact le_max_left _ _
  · rw [signedCut, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))) (abs_nonneg _)

def yangianVectorsOfIncrement (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    (hi : IncrementBound p) : MicroscopicCurrentVectorInput (lineCurrent p .spin) := by
  let η := hi.choose
  have he := hi.choose_spec
  let C := he.2.2.choose
  have hc := he.2.2.choose_spec
  exact ScaleBounds.vectors (yangianFlow p) (signedCut p) he.1 (overlapFloor_pos p hβ hf hU)
    (mul_pos (abs_pos.mpr hU) ((cutYBound_pos p).trans_le (le_max_left _ C)))
    (signedCut_bounds p hβ hf hU he.2.1 hc.2)

theorem testsOfIncrement (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    (hi : IncrementBound p) : CurrentTests (lineCurrent p .spin) :=
  (yangianVectorsOfIncrement p hβ hf hU hi).toCurrentTests

end Hubbard.Line

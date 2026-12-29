module

public import Hubbard.LineYangianOverlap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff and its actual Yangian generator

At scale R the real profile is the smooth transition evaluated at 2−x/R.
The two endpoint values and monotonicity imply an exact total variation
of one for the nonconstant part of each band.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open Yangian

variable {R m n : ℕ}

/-- Smooth real cutoff, sampled at lattice distances. -/
def cutoffProfile (R : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (2-x/R)

def yangianCutoff (R i : ℕ) : ℂ := (cutoffProfile R i : ℂ)

theorem cutoffProfile_smooth (R : ℕ) (n : ℕ) : ContDiff ℝ n (cutoffProfile R) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ n (fun x : ℝ => 2-x/R))

theorem cutoffProfile_antitone (R : ℕ) : Antitone (cutoffProfile R) :=
  fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) _)

theorem cutoffProfile_one (hR : 0 < R) (hm : m ≤ R) : cutoffProfile R m = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : (m:ℝ) / R ≤ 1 := (div_le_one (by positivity : (0:ℝ) < R)).mpr (by exact_mod_cast hm)
  linarith

theorem cutoffProfile_zero (hR : 0 < R) (hm : 2*R ≤ m) : cutoffProfile R m = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((le_div_iff₀ (by positivity : (0:ℝ)<R)).mpr (by exact_mod_cast hm))

theorem yangianCutoff_one (hR : 0 < R) (hm : m ≤ R) : yangianCutoff R m = 1 := by
  rw [yangianCutoff,cutoffProfile_one hR hm,Complex.ofReal_one]

theorem yangianCutoff_zero (hR : 0 < R) (hm : 2*R ≤ m) : yangianCutoff R m = 0 := by
  rw [yangianCutoff,cutoffProfile_zero hR hm,Complex.ofReal_zero]

theorem norm_yangianCutoff (R m : ℕ) : ‖yangianCutoff R m‖ ≤ 1 := by
  rw [yangianCutoff,Complex.norm_real,Real.norm_eq_abs,cutoffProfile,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem norm_weightDiff (R m : ℕ) :
    ‖weightDiff (yangianCutoff R) m‖ = cutoffProfile R m - cutoffProfile R (m+1:ℕ) := by
  rw [weightDiff,yangianCutoff,yangianCutoff, ← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg]
  exact sub_nonneg.mpr (cutoffProfile_antitone R (by exact_mod_cast Nat.le_succ m))

theorem variation_yangianCutoff (R n : ℕ) :
    (∑ i ∈ Finset.range n, ‖weightDiff (yangianCutoff R) (i+1)‖) =
      cutoffProfile R (1:ℕ) - cutoffProfile R (n+1:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,norm_weightDiff,sub_add_sub_cancel]

theorem variation_yangianCutoff_one (hR : 0 < R) :
    (∑ i ∈ Finset.range (2*R), ‖weightDiff (yangianCutoff R) (i+1)‖) = 1 := by
  rw [variation_yangianCutoff,cutoffProfile_one hR hR,cutoffProfile_zero hR (by omega),sub_zero]

variable (p : Model)

def cutY (R : ℕ) : LineHilbert p := yangianY p (yangianCutoff R) (2*R)

def cutDY (R : ℕ) : LineHilbert p := yangianTail p (yangianCutoff R) (2*R)

theorem cutY_generator (hf : p.h = 0) (hU : p.U ≠ 0) (hR : 0 < R) :
    (yangianFlow p).Generates (cutY p R) (cutDY p R) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*R ≠ 0)
  rw [cutY,cutDY,hm]
  exact dy_generator p hf hU _ m (yangianCutoff_zero hR (by omega))

theorem current_cutDY {t : ℝ} (hR : 36 ≤ R) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ)) :
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (cutDY p R))‖ ≤
      bandRate p ^ R * bandMass p * 1040 := by
  have hR' : 0 < R := by omega
  have hw (i : ℕ) (hi : i < R) : yangianCutoff R i = yangianCutoff R (i+1) :=
    (yangianCutoff_one hR' hi.le).trans (yangianCutoff_one hR' hi).symm
  have h := current_yangianTail p (yangianCutoff R) (2*R) hR hw ht
  rw [variation_yangianCutoff_one hR',one_mul] at h
  exact h

end Hubbard.Line
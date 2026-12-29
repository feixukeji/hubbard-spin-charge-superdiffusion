module

public import Hubbard.TraceRefineMean
import Mathlib.Tactic.NoncommRing

/-!
# First-order generator of a refined block

The factors of a fixed block length admit uniform quadratic remainder
bounds in the inverse fine mesh size. In the mixed recursion the
fine-only generator cancels, leaving one copy of the joint generator
for each fine step.
-/

@[expose] public section
noncomputable section
open MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica.Refine
open TraceBrownian TraceTensor
open TraceCouple (fineOnly)

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {U V W : ℕ → R} {Q S T : R}

def FirstOrder (U : ℕ → R) (Q : R) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ‖U n - (1 + (n : ℂ)⁻¹ • Q)‖ ≤ C / (n : ℝ)^2

theorem FirstOrder.one : FirstOrder (fun _ => (1 : R)) 0 :=
  ⟨0, le_rfl, by simp⟩

private theorem deviation {X : R} {C : ℝ} {n : ℕ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (h : ‖X - (1 + (n : ℂ)⁻¹ • Q)‖ ≤ C / (n : ℝ)^2) :
    ‖X - 1‖ ≤ (C + ‖Q‖) / (n : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub X (1 + (n : ℂ)⁻¹ • Q) 1).trans
    (add_le_add (h.trans (div_le_div_of_nonneg_left hC (by positivity)
      (le_self_pow₀ hn' (by decide : 2 ≠ 0)))) ?_)
  rw [add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]

theorem FirstOrder.mul (hu : FirstOrder U Q) (hv : FirstOrder V S) :
    FirstOrder (fun n => U n * V n) (Q+S) := by
  obtain ⟨C, hC, hx⟩ := hu
  obtain ⟨B, hB, hy⟩ := hv
  refine ⟨C+B+(C+‖Q‖)*(B+‖S‖), by positivity, fun n hn => ?_⟩
  have he : U n * V n - (1 + (n : ℂ)⁻¹ • (Q+S)) =
      (U n - (1 + (n : ℂ)⁻¹ • Q) + (V n - (1 + (n : ℂ)⁻¹ • S))) +
        (U n - 1)*(V n - 1) := by
    rw [smul_add]
    noncomm_ring
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (hx n hn) (hy n hn)))
    (norm_mul_le_of_le (deviation hn hC (hx n hn))
      (deviation hn hB (hy n hn)))).trans_eq ?_)
  ring

theorem FirstOrder.add_sub (hu : FirstOrder U Q) (hv : FirstOrder V S)
    (hw : FirstOrder W T) : FirstOrder (fun n => U n + V n - W n) (Q+S-T) := by
  obtain ⟨A, hA, hx⟩ := hu
  obtain ⟨B, hB, hy⟩ := hv
  obtain ⟨C, hC, hz⟩ := hw
  refine ⟨A+B+C, by positivity, fun n hn => ?_⟩
  have he : U n + V n - W n - (1 + (n : ℂ)⁻¹ • (Q+S-T)) =
      (U n - (1 + (n : ℂ)⁻¹ • Q) + (V n - (1 + (n : ℂ)⁻¹ • S))) -
        (W n - (1 + (n : ℂ)⁻¹ • T)) := by
    rw [smul_sub, smul_add]
    abel
  rw [he, add_div, add_div]
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (hx n hn) (hy n hn))) (hz n hn))

theorem FirstOrder.pow (hu : FirstOrder U Q) (r : ℕ) :
    FirstOrder (fun n => U n ^ r) (r • Q) := by
  induction r with
  | zero => simp only [pow_zero, zero_smul]; exact FirstOrder.one
  | succ r ih => simp only [pow_succ, succ_nsmul]; exact ih.mul hu

theorem FirstOrder.mixed (hu : FirstOrder U Q) (hv : FirstOrder V S) (r : ℕ) :
    FirstOrder (fun n => Refine.mixed (U n) (V n) r) (r • Q) := by
  induction r with
  | zero => simp only [Refine.mixed, zero_smul]; exact FirstOrder.one
  | succ r ih =>
    have h := (hu.mul (hv.pow r)).add_sub (hv.mul ih) (hv.mul (hv.pow r))
    rw [show Q + r • S + (S + r • Q) - (S + r • S) = (r+1) • Q by
      rw [succ_nsmul]; abel] at h
    exact h

theorem FirstOrder.rescale {d : ℕ} (hd : 1 ≤ d) (hu : FirstOrder U (d • Q)) :
    FirstOrder (fun n => U (d*n)) Q := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C, hC, fun n hn => ?_⟩
  have hdn : n ≤ d*n := Nat.le_mul_of_pos_left n hd
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he := h (d*n) (hn.trans hdn)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hd', mul_one] at he
  exact he.trans (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hdn) _))

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Fin 2 → Matrix ι ι ℂ) (V : Fin 2 → Fin 3 → Matrix ι ι ℂ) (f : Fin 2 → Bool)

theorem blockMean_error {d : ℕ} (hd : 1 ≤ d) :
    FirstOrder (fun N => blockMean D V f d (d*N)) (gen D V) := by
  have h := meanStep_error D V
  have ht := meanStep_error (fineOnly f D) (fineOnly f V)
  exact FirstOrder.rescale hd (FirstOrder.mixed h ht d)

/-- Entrywise mixed moment error, uniform in the coarse mesh size. -/
theorem mixed_error [Nonempty ι] (hf : f 0 = true ∨ f 1 = true) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a b : Fin 2 → ι,
      Integrable (fun ω => ∏ i, E (D i) (V i) (if f i then d*N else N) ω (a i) (b i)) prob ∧
      ‖(∫ ω, ∏ i, E (D i) (V i) (if f i then d*N else N) ω (a i) (b i) ∂prob) -
        exp (gen D V) a b‖ ≤ C / (N : ℝ) := by
  obtain ⟨M, hM, he⟩ := blockMean_error D V f hd
  obtain ⟨C, hC, h⟩ := TracePower.pow_error_rate (gen D V) M hM
  refine ⟨C, hC, fun N hN a b => ?_⟩
  obtain ⟨hi, hi'⟩ := mixed_expectation D V f hf hd N a b
  refine ⟨hi, ?_⟩
  rw [hi', ← Matrix.sub_apply]
  exact (norm_entry_le ..).trans (h N hN _ (he N hN))

end Hubbard.TraceReplica.Refine

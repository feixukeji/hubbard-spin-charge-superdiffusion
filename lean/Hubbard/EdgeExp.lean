module

public import Hubbard.EdgePath

/-!
# From the path pairing to the actual Gibbs numerator

Taylor expansion is taken in the finite matrix algebra, with convergence
in operator norm. The shift is common to all bond sets and cancels from
the comparison of unnormalised traces.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Edge
open Thermal

variable {L : ℕ} (U μ β : ℝ) (B : Bonds L)

def insertEnd (L : ℕ) : Chain.Space L := Matrix.diagonal fun s => (endpoint s : ℂ)

theorem trace_shifted_power (hb : B ⊆ Chain.openBonds L) (n : ℕ) :
    ((shifted U μ B)^n * insertEnd L).trace.re =
      ∑ f : Path L n, pathWeight U μ B f * endpoint (f 0) := by
  rw [path_trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [insertEnd, Matrix.diagonal_apply, step_entry U μ B _ _ hb,
    ← Complex.ofReal_prod, pathWeight]
  by_cases he : f (Fin.last n) = f 0
  · simp only [he, ite_true, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp [he]

theorem exp_trace_hasSum (A X : Chain.Space L) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (β^n * (A^n * X).trace.re))
      (exp (β • A) * X).trace.re := by
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) (β • A)).mul_right X
  have hm := Complex.reCLM.hasSum ((Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap.hasSum h)
  refine hm.congr_fun (fun n => ?_)
  symm
  change ((expSeries ℝ (Chain.Space L) n (fun _ => β • A)) * X).trace.re = _
  simp only [expSeries_apply_eq, smul_pow, smul_mul_assoc, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]

theorem exp_trace_mono (hβ : 0 ≤ β) (hb : B ⊆ Chain.openBonds L) {A : Bonds L} (ha : A ⊆ B) :
    (exp (β • shifted U μ A) * insertEnd L).trace.re ≤
      (exp (β • shifted U μ B) * insertEnd L).trace.re := by
  refine hasSum_le (fun n => ?_) (exp_trace_hasSum β _ _) (exp_trace_hasSum β _ _)
  rw [trace_shifted_power _ _ _ (ha.trans hb), trace_shifted_power _ _ _ hb]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (path_sum_mono _ _ _ ha _) (pow_nonneg hβ _)) (by positivity)

theorem shifted_weight :
    exp (β • shifted U μ B) =
      Real.exp (β * offset U μ L) • boltzmann β (hamiltonian c Finset.univ B U μ 0) := by
  let H := hamiltonian c Finset.univ B U μ 0
  have he : β • shifted U μ B =
      algebraMap ℝ (Chain.Space L) (β * offset U μ L) + (-(β : ℂ)) • H := by
    rw [shifted, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← Complex.coe_smul,
      Complex.ofReal_mul]
    dsimp [H]
    module
  have hc : Commute (algebraMap ℝ (Chain.Space L) (β * offset U μ L)) ((-(β : ℂ)) • H) :=
    Algebra.commutes _ _
  rw [he, Matrix.exp_add_of_commute _ _ hc,
    ← map_exp (algebraMap ℝ (Chain.Space L)) (continuous_algebraMap _ _),
    ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

theorem gibbs_numerator_mono (hβ : 0 ≤ β) (hb : B ⊆ Chain.openBonds L)
    {A : Bonds L} (ha : A ⊆ B) :
    (boltzmann β (hamiltonian c Finset.univ A U μ 0) * insertEnd L).trace.re ≤
      (boltzmann β (hamiltonian c Finset.univ B U μ 0) * insertEnd L).trace.re := by
  have h := exp_trace_mono U μ β B hβ hb ha
  simp only [shifted_weight, smul_mul_assoc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos _)

variable [NeZero L]

theorem insertEnd_eq :
    insertEnd L = (4:ℝ) • (spinZ c (0 : Fin L) * ∑ i : Fin L, spinZ c i) := by
  have hm : (∑ i : Fin L, spinZ c i) =
      Matrix.diagonal (fun s : Conf L => (height s L : ℂ) / 2) := by
    apply Matrix.ext
    intro s r
    simp only [Matrix.sum_apply, spin_eq, Matrix.diagonal_apply, height, pref_large _ le_rfl]
    by_cases he : s = r <;> simp [he, Finset.sum_div]
  rw [hm, spin_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  unfold insertEnd
  congr 1
  funext s
  have hs : height s 1 = diff s 0 := by
    simpa only [height, Fin.val_zero, zero_add, pref_zero] using pref_succ (diff s) 0
  simp [endpoint, hs, ← Complex.coe_smul]; ring

end Hubbard.Edge


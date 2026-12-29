module

public import Hubbard.LineFieldResponse
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Uniform response bounds on compact field intervals

Changing the applied field simply shifts the corresponding thermodynamic
parameter. The clustering rate depends continuously on that field. Its
maximum on a compact interval is attained by a single reference model
and is strictly less than one. The comparison with this model controls
the full error of every row, including its distant tail.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock

variable (p : Model) (q : Channel) (a : ℝ) {L : ℕ}

/-- Coupling the perturbation −f a Q shifts h or μ by f a / 2. -/
def Model.fieldShift (f : ℝ) : Model :=
  match q with
  | .spin => ⟨p.β, p.U, p.μ, p.h + f*a/2⟩
  | .charge => ⟨p.β, p.U, p.μ + f*a/2, p.h⟩

@[simp] theorem Model.fieldShift_zero : p.fieldShift q a 0 = p := by
  cases q <;> simp [Model.fieldShift]

@[simp] theorem Model.fieldShift_beta (f : ℝ) : (p.fieldShift q a f).β = p.β := by
  cases q <;> rfl

theorem Model.fieldShift_add (f g : ℝ) :
    (p.fieldShift q a f).fieldShift q a g = p.fieldShift q a (f+g) := by
  cases q <;> simp only [Model.fieldShift, Model.mk.injEq] <;>
    simp only [true_and, and_true] <;> ring

theorem fieldHamiltonian_eq (L : ℕ) (f : ℝ) :
    fieldHamiltonian p q a L f = Chain.H L (p.fieldShift q a f).U
      (p.fieldShift q a f).μ (p.fieldShift q a f).h := by
  cases q <;> simp only [fieldHamiltonian, Model.fieldShift, Chain.H, hamiltonian,
    openDensity, density, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_mul] <;> module

theorem fieldMean_eq (X : Chain.Space L) (f : ℝ) :
    fieldMean p q a X f = a * (openExpect (p.fieldShift q a f) X).re := by
  rw [fieldMean, fieldHamiltonian_eq, openExpect, Model.fieldShift_beta]

theorem fieldMean_derivativeAt (X : Chain.Space L) (f : ℝ) :
    HasDerivAt (fieldMean p q a X)
      (p.β * a^2 * (openCov (p.fieldShift q a f) X (openDensity q L)).re) f := by
  have hd := fieldMean_derivative (p.fieldShift q a f) q a X
  have hi := (hasDerivAt_id' f).sub_const f
  have h : HasDerivAt (fieldMean (p.fieldShift q a f) q a X)
      (p.β * a^2 * (openCov (p.fieldShift q a f) X (openDensity q L)).re) (f-f) := by
    rw [sub_self, ← Model.fieldShift_beta p q a f]
    exact hd
  have hc := h.comp (h := fun g => g-f) f hi
  rw [mul_one] at hc
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun g => ?_)
  rw [Function.comp_apply, fieldMean_eq, fieldMean_eq, Model.fieldShift_add, add_sub_cancel]

theorem averageField_derivativeAt (L : ℕ) (f : ℝ) :
    HasDerivAt (fun g => fieldMean p q a (openDensity q L) g / L)
      (p.β * a^2 * (openVariance (p.fieldShift q a f) q L / L)) f := by
  rw [openVariance, ← mul_div_assoc]
  exact (fieldMean_derivativeAt p q a (openDensity q L) f).div_const _

theorem continuous_field_rate : Continuous (fun f => rate (p.fieldShift q a f)) := by
  have h : Continuous (fun f => cutBound (p.fieldShift q a f)) := by
    cases q <;> simp only [cutBound, ExpLocality.bound, thermalStrength, strength,
      Model.fieldShift] <;> fun_prop
  let C : ℝ → ℝ := fun f => 2 * cutBound (p.fieldShift q a f)^2
  have hc : Continuous C := continuous_const.mul (h.pow 2)
  have hp (f : ℝ) : 0 < C f := lt_of_lt_of_le zero_lt_one
    (Cut.replica_constant (one_le_cutBound (p.fieldShift q a f)))
  have hd : Continuous (fun f => Cut.delta (C f)) :=
    continuous_const.div ((continuous_const (y := (16:ℝ))).mul (hc.pow 3))
      (fun f => mul_ne_zero (by norm_num) (pow_ne_zero 3 (hp f).ne'))
  exact (continuous_const (y := (1:ℝ))).sub
    (hd.div ((continuous_const (y := (2:ℝ))).mul hc)
      (fun f => mul_ne_zero (by norm_num) (hp f).ne'))

theorem field_rate_max {K : Set ℝ} (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ r : Model, ∀ f ∈ K, rate (p.fieldShift q a f) ≤ rate r := by
  obtain ⟨f, _, hf⟩ := hk.exists_isMaxOn hne (continuous_field_rate p q a).continuousOn
  exact ⟨p.fieldShift q a f, fun _ h => hf h⟩

theorem rowError_mono {p r : Model} (h : rate p ≤ rate r) (d : ℕ) :
    rowError p d ≤ rowError r d := by
  apply (summable_rowMajorant p d).tsum_le_tsum _ (summable_rowMajorant r d)
  intro x
  exact min_le_min (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rate_pos p).le h _) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rate_pos p).le h _) (by norm_num))

theorem openVariance_bound_of_rate {p r : Model} (h : rate p ≤ rate r) (q : Channel) (L : ℕ) :
    |openVariance p q L - (L:ℝ) * susceptibility p q| ≤
      2 * ∑ k ∈ Finset.range L, rowError r k :=
  (openVariance_bound p q L).trans <| mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => rowError_mono h k) (by norm_num)

end Hubbard.Line


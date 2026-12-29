module

public import Hubbard.ExpLocalityPowers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Uniform locality for exponential conjugations and bond perturbations

The main estimates `two_sided_norm_le` and `two_sided_sub_le` are valid in any
real Banach algebra. In particular, the interactions may contain arbitrary
complex time factors. The rates can be chosen arbitrarily fast, at the cost
of a larger, still volume-independent prefactor. No Gibbs estimate or
thermodynamic limit is used in this module.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace Hubbard.ExpLocality

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {h : ℤ → A} {c : ℤ} {b d X : A} {K u : ℝ} {m : ℕ}

/-- Uniform bound at arbitrary support radius and arbitrary Taylor scale. -/
theorem two_sided_norm_le (S : Finset ℤ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ K) (hbc : Near h c 0 b) (hdc : Near h c 0 d)
    (hx : Near h c m X) (hu : 1 ≤ u) :
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-((∑ i ∈ S, h i) + d))‖ ≤
      4 * majorant (4*K) m (2*u) * ‖X‖ := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hgeo := hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)
  let M := majorant (4*K) m (2*u) * ‖X‖
  have hM : 0 ≤ M := mul_nonneg (majorant_pos _ _ _).le (norm_nonneg _)
  refine ((generator_hasSum _ _ _ _).norm_le_of_bounded (hgeo.mul_left M) ?_).trans ?_
  · intro k
    have hk : u⁻¹^k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu)
    exact (generator_term_le S hK hh hc hb hd hbc hdc hx k hu₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hk) (by positivity))
  · change M * (1 - 1 / 2)⁻¹ ≤ _
    rw [mul_assoc 4]
    change _ ≤ 4 * M
    norm_num
    linarith

/-- Removing or adding interactions at distance at least `m+r` from the
centre changes a local exponential by at most a constant times `u⁻¹^r`.
The scale `u ≥ 1` is arbitrary. -/
theorem two_sided_sub_le (S S' : Finset ℤ) (r : ℕ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ K) (hbc : Near h c 0 b) (hdc : Near h c 0 d)
    (hx : Near h c m X) (hu : 1 ≤ u)
    (heq : ∀ i, |i-c| < ((m+r : ℕ) : ℤ) → (i ∈ S ↔ i ∈ S')) :
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-((∑ i ∈ S, h i) + d)) -
      exp ((∑ i ∈ S', h i) + b) * X * exp (-((∑ i ∈ S', h i) + d))‖ ≤
      4 * majorant (4*K) m (2*u) * ‖X‖ * u⁻¹^r := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hgeo := hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)
  let M := majorant (4*K) m (2*u) * ‖X‖
  have hM : 0 ≤ M := mul_nonneg (majorant_pos _ _ _).le (norm_nonneg _)
  have hdiff := (generator_hasSum (∑ i ∈ S, h i) b d X).sub
    (generator_hasSum (∑ i ∈ S', h i) b d X)
  refine (hdiff.norm_le_of_bounded (hgeo.mul_left (2 * M * u⁻¹^r)) ?_).trans ?_
  · intro k
    by_cases hk : k < r
    · rw [generator_pow_eq S S' (m+r) hc hbc hdc heq k hx (by omega), sub_self, norm_zero]
      positivity
    · have hk' : u⁻¹^k ≤ u⁻¹^r :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu) (le_of_not_gt hk)
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (generator_term_le S hK hh hc hb hd hbc hdc hx k hu₀)
        (generator_term_le S' hK hh hc hb hd hbc hdc hx k hu₀)).trans ?_
      change M * u⁻¹^k * (1/2 : ℝ)^k + M * u⁻¹^k * (1/2 : ℝ)^k ≤ _
      rw [← two_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity))
        (by positivity)
  · change 2 * M * u⁻¹^r * (1 - 1 / 2)⁻¹ ≤ _
    unfold M
    norm_num
    exact le_of_eq (by ring)

end General

private theorem bound_eq (K : ℝ) :
    bound K = 4 * majorant (4*K) 0 (2*4) := by
  unfold bound majorant
  push_cast
  ring_nf

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {K : ℝ} {c : ℤ} {h : ℤ → Matrix n n ℂ} {b X : Matrix n n ℂ}

omit [Nonempty n] in
/-- Perturbation and insertion with a single-site centre. -/
theorem norm_le (S : Finset ℤ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (hX : ∀ i, 1 < |i-c| → Commute (h i) X) :
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-(∑ i ∈ S, h i))‖ ≤ bound K * ‖X‖ := by
  have hz : Near h c 0 0 := fun _ _ => Commute.zero_right _
  have hd := two_sided_norm_le (m := 0) (u := 4) S hK hh hc hb
    ((norm_zero (E := Matrix n n ℂ)).le.trans hK) (by simpa [Near] using hbc) hz
    (by simpa [Near] using hX) (by norm_num)
  simpa only [add_zero, bound_eq] using hd

omit [Nonempty n] in
/-- Exponential insensitivity to bonds outside a window around `c`. -/
theorem sub_le (S S' : Finset ℤ) (r : ℕ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (hX : ∀ i, 1 < |i-c| → Commute (h i) X)
    (heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S')) :
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-(∑ i ∈ S, h i)) -
      exp ((∑ i ∈ S', h i) + b) * X * exp (-(∑ i ∈ S', h i))‖ ≤
      bound K * ‖X‖ * (1/4 : ℝ)^r := by
  have hz : Near h c 0 0 := fun _ _ => Commute.zero_right _
  have hd := two_sided_sub_le (m := 0) (u := 4) S S' r hK hh hc hb
    ((norm_zero (E := Matrix n n ℂ)).le.trans hK) (by simpa [Near] using hbc) hz
    (by simpa [Near] using hX) (by norm_num) (by simpa using heq)
  simpa only [add_zero, bound_eq, one_div] using hd

theorem perturb_le (S : Finset ℤ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b) :
    ‖exp ((∑ i ∈ S, h i) + b) * exp (-(∑ i ∈ S, h i))‖ ≤ bound K := by
  simpa using norm_le (X := 1) S hK hh hc hb hbc (fun _ _ => Commute.one_right _)

theorem perturb_sub_le (S S' : Finset ℤ) (r : ℕ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S')) :
    ‖exp ((∑ i ∈ S, h i) + b) * exp (-(∑ i ∈ S, h i)) -
      exp ((∑ i ∈ S', h i) + b) * exp (-(∑ i ∈ S', h i))‖ ≤
      bound K * (1/4 : ℝ)^r := by
  simpa using sub_le (X := 1) S S' r hK hh hc hb hbc (fun _ _ => Commute.one_right _) heq

/-- The opposite perturbation, which is the inverse of the first one. -/
theorem inverse_le (S : Finset ℤ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b) :
    ‖exp (∑ i ∈ S, h i) * exp (-((∑ i ∈ S, h i) + b))‖ ≤ bound K := by
  have hz : Near h c 0 0 := fun _ _ => Commute.zero_right _
  have hd := two_sided_norm_le (m := 0) (u := 4) (X := 1) S hK hh hc
    ((norm_zero (E := Matrix n n ℂ)).le.trans hK) hb hz (by simpa [Near] using hbc)
    (fun _ _ => Commute.one_right _) (by norm_num)
  simpa only [add_zero, bound_eq, mul_one, norm_one] using hd

theorem inverse_sub_le (S S' : Finset ℤ) (r : ℕ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S')) :
    ‖exp (∑ i ∈ S, h i) * exp (-((∑ i ∈ S, h i) + b)) -
      exp (∑ i ∈ S', h i) * exp (-((∑ i ∈ S', h i) + b))‖ ≤
      bound K * (1/4 : ℝ)^r := by
  have hz : Near h c 0 0 := fun _ _ => Commute.zero_right _
  have hd := two_sided_sub_le (m := 0) (u := 4) (X := 1) S S' r hK hh hc
    ((norm_zero (E := Matrix n n ℂ)).le.trans hK) hb hz (by simpa [Near] using hbc)
    (fun _ _ => Commute.one_right _) (by norm_num) (by simpa using heq)
  simpa only [add_zero, bound_eq, mul_one, norm_one, one_div] using hd

omit [Nonempty n] in
theorem conjugate_le (S : Finset ℤ) (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hX : ∀ i, 1 < |i-c| → Commute (h i) X) :
    ‖exp (∑ i ∈ S, h i) * X * exp (-(∑ i ∈ S, h i))‖ ≤ bound K * ‖X‖ := by
  simpa only [add_zero] using norm_le (b := 0) (c := c) S hK hh hc (by simpa using hK)
    (fun _ _ => Commute.zero_right _) hX

omit [Nonempty n] in
theorem conjugate_sub_le (S S' : Finset ℤ) (r : ℕ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (hX : ∀ i, 1 < |i-c| → Commute (h i) X)
    (heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S')) :
    ‖exp (∑ i ∈ S, h i) * X * exp (-(∑ i ∈ S, h i)) -
      exp (∑ i ∈ S', h i) * X * exp (-(∑ i ∈ S', h i))‖ ≤
      bound K * ‖X‖ * (1/4 : ℝ)^r := by
  simpa only [add_zero] using sub_le (b := 0) (c := c) S S' r hK hh hc (by simpa using hK)
    (fun _ _ => Commute.zero_right _) hX heq

end Matrices

theorem property (K : ℝ) : Property K (bound K) where
  pos := bound_pos K
  norm_le := fun S hK hh hc hb hbc hX => norm_le S hK hh hc hb hbc hX
  sub_le := fun S S' r hK hh hc hb hbc hX heq => sub_le S S' r hK hh hc hb hbc hX heq

end Hubbard.ExpLocality

module

public import Hubbard.RingDriftCurrent
import Mathlib.Tactic.Choose

/-!
# The auxiliary matrix drift from physical ring current pairings

The comparison is in the operator norm on the two-dimensional auxiliary
space. The onsite term vanishes by reflection. The ordered spin-pair and
current terms converge separately, and the line insertion identity combines
them into the ordinary edge coefficient.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingDrift
open Fock RingWindow Finset
open RingTripleLimit (S)
open Insertion (axes e)

variable (p : Model)

/-- Ordered spin-pair coefficient at fixed Cartesian indices. -/
def pair (n : ℕ) [NeZero n] (a b : Axis) : ℂ :=
  ∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n))))

def linePair (a b : Axis) : ℂ :=
  ∑' r : ℕ, ∑' x : ℤ,
    state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((r+1 : ℕ) : ℤ)))

def currentPair (n : ℕ) [NeZero n] (a : Axis) : ℂ :=
  ringExpect p (total .spin n * j a 0)

def lineCurrentPair (a : Axis) : ℂ :=
  ∑' x : ℤ, state p (currentOp .spin x * currentAxis a 0)

def currentMatrix (a : Axis) : AuxSplit.Mat ℂ := (2 * (p.U : ℂ))⁻¹ • e a

private theorem axis_bound (f g : Axis → AuxSplit.Mat ℂ) (K : Axis → ℝ) (L : ℝ)
    (h : ∀ a, ‖f a - g a‖ ≤ K a / L) :
    ‖(∑ a ∈ axes, f a) - ∑ a ∈ axes, g a‖ ≤ (∑ a ∈ axes, K a) / L := by
  rw [← sum_sub_distrib, Finset.sum_div]
  exact (norm_sum_le ..).trans (sum_le_sum fun a _ => h a)

private theorem matrix_bound {x y : ℂ} {K L : ℝ} (h : ‖x-y‖ ≤ K/L) (A : AuxSplit.Mat ℂ) :
    ‖x • A - y • A‖ ≤ K * ‖A‖ / L := by
  rw [← sub_smul, norm_smul, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem pair_bound (hh : p.h = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖(∑ a ∈ axes, ∑ b ∈ axes, pair p n a b • (e a * e b)) -
        ∑ a ∈ axes, ∑ b ∈ axes, linePair p a b • (e a * e b)‖ ≤ B / ((2*n : ℕ) : ℝ) := by
  choose K hK he using fun a b => RingTripleLimit.limit p a b hh
  let C := fun a b => K a b * ‖e a * e b‖
  refine ⟨∑ a ∈ axes, ∑ b ∈ axes, C a b, ?_, ?_⟩
  · exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (hK a b).le (norm_nonneg _)
  · intro n _ hn
    refine axis_bound _ _ (fun a => ∑ b ∈ axes, C a b) _ fun a => ?_
    exact axis_bound _ _ (C a) _ fun b => matrix_bound (he a b n hn) (e a * e b)

private theorem current_matrix_bound (hh : p.h = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖(∑ a ∈ axes, currentPair p n a • currentMatrix p a) -
        ∑ a ∈ axes, lineCurrentPair p a • currentMatrix p a‖ ≤ B / ((2*n : ℕ) : ℝ) := by
  let C := fun a => currentCost p * ‖currentMatrix p a‖
  refine ⟨∑ a ∈ axes, C a, sum_nonneg fun _ _ =>
    mul_nonneg (currentCost_pos p).le (norm_nonneg _), ?_⟩
  intro n _ hn
  exact axis_bound _ _ C _ fun a => matrix_bound (current_bound p hh hn a) (currentMatrix p a)

/-- The physical finite-ring drift, including the single-site quadratic
coefficient and the directed bond contribution. -/
def drift (n : ℕ) [NeZero n] : AuxSplit.Mat ℂ :=
  (susceptibility p .spin)⁻¹ •
    ((∑ a ∈ axes, ∑ b ∈ axes, pair p n a b • (e a * e b)) +
     (∑ a ∈ axes, currentPair p n a • currentMatrix p a) -
     ringExpect p (total .spin n * (∑ a ∈ axes, S a (0 : Fin (2*n)) * S a 0)) •
        ((1/8 : ℂ) • (1 : AuxSplit.Mat ℂ)))

theorem drift_bound (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖drift p n - (ordinaryEdge p / (2 * susceptibility p .spin) : ℝ) • e .z‖ ≤
        C / ((2*n : ℕ) : ℝ) := by
  obtain ⟨B, hB, hp⟩ := pair_bound p hh
  obtain ⟨D, hD, hc⟩ := current_matrix_bound p hh
  refine ⟨‖(susceptibility p .spin)⁻¹‖ * (B+D) + 1, by positivity, ?_⟩
  intro n _ hn
  rw [drift, ← Insertion.insertion_factor p hβ hh hu, onsite p n, Insertion.onsite_sum_zero p hh,
    zero_smul, sub_zero, sub_zero, ← smul_sub, add_sub_add_comm, norm_smul]
  have h := (norm_add_le _ _).trans (add_le_add (hp n hn) (hc n hn))
  rw [← add_div] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- The drift estimate with all finite-ring coefficients displayed. -/
theorem limit (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖(susceptibility p .spin)⁻¹ •
        ((∑ a ∈ axes, ∑ b ∈ axes,
          (∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n))))) •
            (e a * e b)) +
         (∑ a ∈ axes, ringExpect p (total .spin n * j a 0) • ((2 * (p.U : ℂ))⁻¹ • e a)) -
         ringExpect p (total .spin n * (∑ a ∈ axes, S a (0 : Fin (2*n)) * S a 0)) •
           ((1/8 : ℂ) • (1 : AuxSplit.Mat ℂ))) -
        (ordinaryEdge p / (2 * susceptibility p .spin) : ℝ) • e .z‖ ≤ C / ((2*n : ℕ) : ℝ) :=
  drift_bound p hh hβ hu

end Hubbard.Line.RingDrift

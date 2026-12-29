module

public import Hubbard.RingTripleLimitDecay
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The ordered three-point sum on a finite ring and on the line

Sum the comparison error over the separation and the current coordinate.
The summable geometric majorant gives an exponential estimate and hence
the inverse-length bound required for the ordered spin pair.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingTripleLimit
open RingWindow Finset

variable (p : Model) (a b : Axis)

def envelope (t : ℕ × ℤ) := ratio p ^ t.1 * ratio p ^ t.2.natAbs

private theorem envelope_sum : Summable (envelope p) := by
  have hp := (ratio_pos p).le
  have hs := summable_geometric_of_lt_one hp (ratio_lt p)
  have hz : Summable (fun x : ℤ => ratio p ^ x.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hs
  exact hs.mul_of_nonneg hz (fun _ => pow_nonneg hp _) (fun _ => pow_nonneg hp _)

def mass := ∑' t, envelope p t

theorem mass_nonneg : 0 ≤ mass p := by
  have := ratio_pos p
  exact tsum_nonneg fun _ => by unfold envelope; positivity

private theorem line_hasSum (hh : p.h = 0) :
    HasSum (fun t : ℕ × ℤ => lineTerm p a b (t.1+1) t.2)
      (∑' r : ℕ, ∑' x : ℤ, lineTerm p a b (r+1) x) := by
  have hs : Summable (fun t : ℕ × ℤ => lineTerm p a b (t.1+1) t.2) :=
    (summable_triple_norm p hh a b).of_norm
  exact hs.tsum_prod ▸ hs.hasSum

private theorem mul_ratio_pow (n : ℕ) :
    (n : ℝ) * ratio p ^ n ≤ (1-ratio p)⁻¹ := by
  have hp := (ratio_pos p).le
  have hs := hasSum_geometric_of_lt_one hp (ratio_lt p)
  calc
    _ = ∑ _i ∈ range n, ratio p ^ n := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range n, ratio p ^ i :=
      sum_le_sum fun i hi => pow_le_pow_of_le_one hp (ratio_lt p).le (mem_range.mp hi).le
    _ ≤ _ := hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hp _) |>.trans_eq hs.tsum_eq

section Ring
variable {n : ℕ} [NeZero n]

private theorem finite_hasSum (n : ℕ) [NeZero n] :
    HasSum (finiteTerm p a b n)
      (∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n))))) := by
  let D := range (n-1) ×ˢ offsets n
  have h (t : ℕ × ℤ) (ht : t ∉ D) : finiteTerm p a b n t = 0 := by
    unfold finiteTerm
    apply ite_eq_right
    intro he
    exact ht (mem_product.mpr ⟨mem_range.mpr (by omega), he.2⟩)
  have he : (∑ t ∈ D, finiteTerm p a b n t) =
      ∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n)))) := by
    unfold D
    rw [sum_product]
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Ico]; omega
    · intro i _ j _ he; omega
    · intro r hr
      rw [mem_Ico] at hr
      exact ⟨r-1, mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [row_eq]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hi
      exact ite_eq_left ⟨by dsimp; omega, hx⟩
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero h

theorem exponential (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖(∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n))))) -
      (∑' r : ℕ, ∑' x : ℤ, lineTerm p a b (r+1) x)‖ ≤
      errorCost p * ratio p ^ n * mass p := by
  have he := (finite_hasSum p a b n).sub (line_hasSum p a b hh)
  have hb := (envelope_sum p).hasSum.mul_left (errorCost p * ratio p ^ n)
  refine he.norm_le_of_bounded hb fun t => ?_
  refine (comparison p a b hh hn t).trans_eq ?_
  simp only [envelope, pow_add, mul_assoc]

end Ring

/-- Ordered current-spin-spin comparison. The CAR product is kept in
the stated order, including displacements with overlapping supports. -/
theorem limit (hh : p.h = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 8 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ‖(∑ r ∈ Ico 1 n, ringExpect p (total .spin n * (S a 0 * S b (r : Fin (2*n))))) -
        (∑' r : ℕ, ∑' x : ℤ,
          state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((r+1 : ℕ) : ℤ))))‖ ≤
        C / ((2*n : ℕ) : ℝ) := by
  have hp := errorCost_pos p
  have hm := mass_nonneg p
  have hq := sub_pos.mpr (ratio_lt p)
  refine ⟨2 * errorCost p * (1-ratio p)⁻¹ * mass p + 1, by positivity, ?_⟩
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  refine (exponential p a b hh hn).trans ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2*n : ℕ) : ℝ))]
  push_cast
  calc
    _ = 2 * errorCost p * ((n : ℝ) * ratio p ^ n) * mass p := by ring
    _ ≤ 2 * errorCost p * (1-ratio p)⁻¹ * mass p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_ratio_pow p n) (by positivity)) hm
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

end Hubbard.Line.RingTripleLimit

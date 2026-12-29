module

public import Hubbard.RingCutExpansionShift

/-!
# Ordered word expansions for open coefficients and translated cuts

For a crossing tile of fixed width, offset and degree, the sum over the
translated cut is the position sum of the first letter. Only its two
auxiliary indices and the three finite shape choices affect the cost.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open AuxRebuild Line Line.RingMarked Fock Finset

variable (p : Model) {n k w d : ℕ} [NeZero n]

theorem openCoeff_expansion (hh : p.h = 0) (hn : 6 ≤ n) (k : ℕ) :
    Expansion p (bound p) false k (2*200^k) (fun _ : Unit => openCoeff p n k) := by
  simp only [openCoeff,Matrix.trace,Matrix.diag_apply,Finset.smul_sum]
  refine Expansion.mono (c := ((univ : Finset (Fin 2)).card:ℝ) * 200^k) (d := k)
    ?_ le_rfl (by simp)
  refine Expansion.sum _ _ fun i _ => ?_
  simpa only [tiled,read_zero_eq] using
    tiled_expansion p hh hn k (fun _ : Unit => 0) (fun _ => 0) i i

/-- The origin offset `b` is arbitrary; the same position is used for the
head and for the complementary interval. -/
theorem crossing_expansion (hh : p.h = 0) (hn : 6 ≤ n) (b : Fin (2*n))
    (hw : w ∈ Icc (2:ℕ) 3) (hd : d ∈ Icc 2 (min k 3)) :
    Expansion p (bound p) false k (4*200^k) (fun _ : Unit =>
      scale n k • ∑ a : Fin (2*n), Matrix.trace
        (tile annihilator p.U (b+a) 0 w d * tiled annihilator p.U (b+a) w (2*n) (k-d))) := by
  rw [mem_Icc] at hd hw
  have hd' : d ∈ headOrders false k :=
    mem_filter.mpr ⟨mem_orders.mpr (by omega),by simp⟩
  have hdk : d ≤ k := by omega
  have hw' : w ∈ range 7 := mem_range.mpr (by omega)
  have he : scale n k • (∑ a : Fin (2*n), Matrix.trace
        (tile annihilator p.U (b+a) 0 w d * tiled annihilator p.U (b+a) w (2*n) (k-d))) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin (2*n),
        scale n k • (tile annihilator p.U (b+a) 0 w d i j *
          tiled annihilator p.U (b+a) w (2*n) (k-d) j i) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he]
  refine Expansion.mono (c := (univ : Finset (Fin 2)).card *
    ((univ : Finset (Fin 2)).card * (200:ℝ)^k)) (d := k) ?_ le_rfl ?_
  · refine Expansion.sum _ _ fun i _ => Expansion.sum _ _ fun j _ => ?_
    have ht := tiled_expansion p hh hn (k-d) (ι := Unit × Fin (2*n))
      (fun y => b+y.2) (fun _ => w) j i
    have hp := ht.front (entry_letter p hh hn hd' hw' i j)
      (fun _ => b-(n:Fin (2*n))) (fun _ _ => 1) (by simp)
    refine (hp.mono (Nat.add_sub_of_le hdk).le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 200) (Nat.sub_le k d))).congr ?_
    intro u
    rw [Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [entry_shift,one_smul,mul_smul_comm,smul_smul,← scale_add,Nat.add_sub_of_le hdk]
    rfl
  · simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
    exact le_of_eq (by ring)

/-- Summing the physical translations of the cut discrepancy has a cost
independent of the number of sites, including in degrees zero and one. -/
theorem cutError_expansion (hh : p.h = 0) (hn : 6 ≤ n) (k : ℕ) :
    Expansion p (bound p) false k (32*200^k) (fun _ : Unit =>
      ∑ a : Fin (2*n), ringShift a (cutError p n k)) := by
  rw [sum_shift_cutError p hn]
  refine Expansion.mono (c := (Icc (2:ℕ) 3).card * (2 * (2 * (4 * (200:ℝ)^k))))
    (d := k) ?_ le_rfl ?_
  · refine Expansion.sum _ _ fun w hw => ?_
    have hw' : ((Ico (1:ℕ) w).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (Ico (1:ℕ) w).card ≤ 2 by rw [Nat.card_Ico]; rw [mem_Icc] at hw; omega)
    refine Expansion.mono (d := k) ?_ le_rfl (mul_le_mul_of_nonneg_right hw' (by positivity))
    refine Expansion.sum _ _ fun h _ => ?_
    have hd' : ((Icc 2 (min k 3)).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (Icc 2 (min k 3)).card ≤ 2 by rw [Nat.card_Icc]; omega)
    refine Expansion.mono (d := k) ?_ le_rfl (mul_le_mul_of_nonneg_right hd' (by positivity))
    exact Expansion.sum _ _ fun _ hd => crossing_expansion p hh hn (-(h:Fin (2*n))) hw hd
  · rw [show (Icc (2:ℕ) 3).card = 2 by decide,Nat.cast_ofNat]
    exact le_of_eq (by ring)

end Hubbard.RingSeries

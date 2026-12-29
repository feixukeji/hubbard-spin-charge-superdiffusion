module

public import Hubbard.TraceSystem
public import Hubbard.TraceHigh
public import Hubbard.TraceGenerator
import Hubbard.ReplicaCore

/-!
# Operator norms independent of the Taylor cutoff

Each counter matrix is a truncated shift tensored with an auxiliary
block. Multiplying the shift by its adjoint gives a diagonal projection,
so the operator norm bound only involves the two-dimensional block.
-/

@[expose] public section
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open Line RingSeries Finset

namespace CounterNorm

def shift (K d : ℕ) : Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  Matrix.of fun i j => if i.val + d = j.val then 1 else 0

theorem shift_mul_star (K d : ℕ) :
    shift K d * star (shift K d) =
      Matrix.diagonal (fun i : Fin (K+1) => if i.val + d ≤ K then (1:ℂ) else 0) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Matrix.star_apply,shift,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases hi : i.val + d ≤ K
  · let t : Fin (K+1) := ⟨i.val+d, by omega⟩
    rw [ite_eq_left hi,sum_eq_single_of_mem t (mem_univ _)]
    · have he : j.val + d = t.val ↔ i = j := by dsimp [t]; omega
      rw [ite_eq_left (show i.val + d = t.val from rfl)]
      simp only [he,one_mul]
      split <;> simp
    · intro u _ hu
      have h : i.val + d ≠ u.val := fun e => hu (Fin.ext e.symm)
      rw [ite_eq_right h,zero_mul]
  · rw [ite_eq_right hi,ite_self]
    refine sum_eq_zero fun u _ => ?_
    rw [ite_eq_right (by omega : i.val + d ≠ u.val),zero_mul]

theorem norm_shift_le (K d : ℕ) : ‖shift K d‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,sq,one_pow,← CStarRing.norm_self_mul_star,
    shift_mul_star,Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split <;> simp

theorem norm_shift_block_le (K d : ℕ) (A : AuxSplit.Mat ℂ) :
    ‖shift K d ⊗ₖ A‖ ≤ ‖A‖ :=
  (Cut.norm_kronecker_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_shift_le K d))

theorem star_basis (a : Axis) : star (Insertion.e a) = -Insertion.e a := by
  apply Matrix.ext
  intro i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply,Insertion.e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux]

theorem norm_basis (a : Axis) : ‖Insertion.e a‖ = 1/2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),sq,
    ← CStarRing.norm_star_mul_self,star_basis,neg_mul,RingLocalGenerator.basis_square,
    norm_neg,norm_smul,norm_one]
  norm_num [norm_div,Complex.norm_ofNat]

def noiseBlock (z : Bool) (a : Axis) : AuxSplit.Mat ℂ :=
  Matrix.of fun i j => vectorEntry z i j a

theorem norm_noiseBlock_le (z : Bool) (a : Axis) : ‖noiseBlock z a‖ ≤ 1 := by
  cases z with
  | false =>
    change ‖Insertion.e a‖ ≤ 1
    rw [norm_basis]
    norm_num
  | true =>
    have h : noiseBlock true a = if a = .z then 1 else 0 := by
      apply Matrix.ext
      intro i j
      by_cases ha : a = .z <;> by_cases hij : i = j <;>
        simp [noiseBlock,vectorEntry,diagSlot,RingCrossGenerator.c,ha,hij,Matrix.one_apply]
    rw [h]
    split <;> simp

end CounterNorm

open CounterNorm

theorem norm_driftBlock_le (ξ : ℝ) (hξ : |ξ| ≤ 1) : ‖driftBlock ξ‖ ≤ 7/8 := by
  have hs : RingLocalGenerator.squares = (-3/4:ℂ) • (1 : AuxSplit.Mat ℂ) := by
    rw [RingLocalGenerator.squares,Insertion.sum_axes]
    simp only [RingLocalGenerator.basis_square,← add_smul]
    congr 1
    ring
  rw [driftBlock,hs]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,norm_one,norm_smul,norm_basis,Complex.norm_real,Real.norm_eq_abs]
  norm_num [norm_div,Complex.norm_ofNat]
  linarith

theorem norm_D_le (K : ℕ) (z : Bool) (ξ : ℝ) (hξ : |ξ| ≤ 1) : ‖D K z ξ‖ ≤ 7/8 := by
  cases z with
  | false =>
    have he : D K false ξ = shift K 2 ⊗ₖ driftBlock ξ := by
      apply Matrix.ext
      rintro ⟨i,u⟩ ⟨j,v⟩
      rw [Matrix.kronecker_apply]
      simp [D,shift,ite_mul]
    rw [he]
    exact (norm_shift_block_le ..).trans (norm_driftBlock_le ξ hξ)
  | true =>
    have he : D K true ξ = 0 := by ext; simp [D]
    rw [he,norm_zero]
    norm_num

theorem norm_noise_le (K : ℕ) (z : Bool) (a : Fin 3) : ‖noise K z a‖ ≤ 1 := by
  let u : Axis := if a = 0 then .x else if a = 1 then .y else .z
  have he : noise K z a = shift K 1 ⊗ₖ noiseBlock z u := by
    apply Matrix.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.kronecker_apply]
    simp [noise,shift,noiseBlock,u,ite_mul]
  rw [he]
  exact (norm_shift_block_le ..).trans (norm_noiseBlock_le z u)

/-- A single radius works for all cutoffs and both types of slots. -/
theorem counter_norm_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (K : ℕ) (z : Bool) (ξ : ℝ), |ξ| ≤ 1 →
      ‖D K z ξ‖ ≤ R^2 ∧ ∀ a, ‖noise K z a‖ ≤ R := by
  refine ⟨1,le_rfl,fun K z ξ hξ => ⟨?_,norm_noise_le K z⟩⟩
  exact (norm_D_le K z ξ hξ).trans (by norm_num)

theorem norm_gen_drives_le (K : ℕ) (s : Slots) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖TraceReplica.gen (drives K s ξ) (fields K s)‖ ≤ 3/2 * ((s.length:ℝ)+1)^2 := by
  have hd (i : Fin s.length) : ‖drives K s ξ i‖ ≤ (1:ℝ)^2 :=
    (norm_D_le K (s.get i).isNone ξ hξ).trans (by norm_num)
  have hv (i : Fin s.length) (a : Fin 3) : ‖fields K s i a‖ ≤ 1 :=
    norm_noise_le K (s.get i).isNone a
  refine (TraceReplica.norm_gen_le _ _ zero_le_one hd hv).trans ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) s.length]

theorem gen_norm_bound :
    ∃ C > (0:ℝ), ∀ (K : ℕ) (s : Slots) (ξ : ℝ), |ξ| ≤ 1 →
      ‖TraceReplica.gen (drives K s ξ) (fields K s)‖ ≤ C * ((s.length:ℝ)+1)^2 :=
  ⟨3/2,by norm_num,norm_gen_drives_le⟩

end Hubbard.TraceSystem

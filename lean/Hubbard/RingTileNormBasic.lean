module

public import Hubbard.AuxInsertion
public import Hubbard.BoxTerms

/-!
# Entrywise bounds for short physical interval matrices

The norm is the operator norm of each physical entry. The bounds for
auxiliary multiplication only use sums over the two auxiliary indices,
so there is no factor depending on the dimension of the Fock space.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingTileNorm
open AuxSplit AuxTile AuxHermitian AuxEnds Finset

variable {A : Type*} [NormedRing A] {a b : ℝ}

def Entries (X : Mat A) (C : ℝ) := ∀ i j, ‖X i j‖ ≤ C
def Components (X : Vec A) (C : ℝ) := ∀ i, ‖X i‖ ≤ C

theorem sum_bound {ι : Type*} {s : Finset ι} {f : ι → A} {n : ℕ}
    (hs : s.card ≤ n) (ha : 0 ≤ a) (hf : ∀ i ∈ s, ‖f i‖ ≤ a) :
    ‖∑ i ∈ s, f i‖ ≤ (n : ℝ) * a := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

theorem add_bound {X Y : A} (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) : ‖X+Y‖ ≤ a+b :=
  (norm_add_le _ _).trans (add_le_add hx hy)

theorem sub_bound {X Y : A} (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) : ‖X-Y‖ ≤ a+b :=
  (norm_sub_le _ _).trans (add_le_add hx hy)

theorem smul_bound [NormedAlgebra ℂ A] {X : A} (z : ℂ) (hx : ‖X‖ ≤ a) :
    ‖z • X‖ ≤ ‖z‖ * a := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

namespace Entries
variable {X Y : Mat A}

theorem nonneg (hx : Entries X a) : 0 ≤ a := (norm_nonneg _).trans (hx 0 0)

theorem mono (hx : Entries X a) (h : a ≤ b) : Entries X b := fun i j => (hx i j).trans h

theorem zero (ha : 0 ≤ a) : Entries (0 : Mat A) a := by
  intro i j
  simpa using ha

theorem one [NormOneClass A] : Entries (1 : Mat A) 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem add (hx : Entries X a) (hy : Entries Y b) : Entries (X+Y) (a+b) :=
  fun i j => add_bound (hx i j) (hy i j)

theorem sub (hx : Entries X a) (hy : Entries Y b) : Entries (X-Y) (a+b) :=
  fun i j => sub_bound (hx i j) (hy i j)

theorem neg (hx : Entries X a) : Entries (-X) a := by
  intro i j
  simpa using hx i j

theorem mul (hx : Entries X a) (hy : Entries Y b) : Entries (X*Y) (2*(a*b)) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  exact add_bound (norm_mul_le_of_le (hx i 0) (hy 0 j)) (norm_mul_le_of_le (hx i 1) (hy 1 j))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Mat A} {n : ℕ} (hs : s.card ≤ n)
    (ha : 0 ≤ a) (hf : ∀ i ∈ s, Entries (f i) a) :
    Entries (∑ i ∈ s, f i) (n*a) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_bound hs ha fun x hx => hf x hx i j

theorem convolution {X Y : ℕ → Mat A} {k : ℕ} (hk : k ≤ 6)
    (hx : ∀ i, i ≤ k → Entries (X i) a) (hy : ∀ i, i ≤ k → Entries (Y i) b) :
    Entries (conv X Y k) (7 * (2 * (a*b))) := by
  have ha := (hx 0 (Nat.zero_le _)).nonneg
  have hb := (hy 0 (Nat.zero_le _)).nonneg
  have hs : (range (k+1)).card ≤ 7 := by rw [card_range]; omega
  have h := sum (f := fun i => X i * Y (k-i)) hs (show 0 ≤ 2*(a*b) by positivity)
    (fun i hi => (hx i (Nat.le_of_lt_succ (mem_range.mp hi))).mul (hy (k-i) (Nat.sub_le ..)))
  simpa only [Nat.cast_ofNat, conv] using h

variable [NormedAlgebra ℂ A]

theorem smul (hx : Entries X a) (z : ℂ) : Entries (z • X) (‖z‖ * a) :=
  fun i j => smul_bound z (hx i j)

theorem contract (hx : Entries X a) {z : ℂ} (hz : ‖z‖ ≤ 1) : Entries (z • X) a :=
  (hx.smul z).mono (mul_le_of_le_one_left hx.nonneg hz)

theorem scalar_bound {x : A} (hx : ‖x‖ ≤ a) : Entries (scalar x) a := by
  intro i j
  change ‖if i = j then x else 0‖ ≤ a
  split
  · exact hx
  · rw [norm_zero]; exact (norm_nonneg _).trans hx

theorem aux_bound {P : Vec A} (hp : Components P a) : Entries (aux P) a := by
  have ha := (norm_nonneg _).trans (hp 0)
  have hi (i : Fin 3) : ‖Complex.I • P i‖ ≤ a := by simpa using smul_bound Complex.I (hp i)
  have ht : Entries (twiceAux P) (a+a) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖-(Complex.I • P 2)‖ ≤ _
      rw [norm_neg]
      exact (hi 2).trans (le_add_of_nonneg_right ha)
    · exact sub_bound (by rw [norm_neg]; exact hi 0) (hp 1)
    · exact add_bound (by rw [norm_neg]; exact hi 0) (hp 1)
    · exact (hi 2).trans (le_add_of_nonneg_right ha)
  exact (ht.smul (1/2 : ℂ)).mono (by simp; linarith)

theorem derivative {K : A} (hx : Entries X a) (hK : ‖K‖ ≤ b) :
    Entries (matrixDeriv K X) (b*a + a*b) := by
  intro i j
  rw [matrixDeriv_apply, deriv_apply, Ring.lie_def, norm_smul, Complex.norm_I, one_mul]
  exact sub_bound (norm_mul_le_of_le hK (hx i j)) (norm_mul_le_of_le (hx i j) hK)

variable [StarRing A] [NormedStarGroup A]

omit [NormedAlgebra ℂ A] in
theorem reflected (hx : Entries X a) : Entries (reflect X) a := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reflect] <;> apply hx

theorem hermitian (hx : Entries X a) : Entries (herm X) a :=
  ((hx.add hx.reflected).smul (1/2 : ℂ)).mono (by simp; linarith)

end Entries
end Hubbard.RingTileNorm

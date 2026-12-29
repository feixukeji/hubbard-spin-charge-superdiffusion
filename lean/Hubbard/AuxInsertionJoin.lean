module

public import Hubbard.AuxInsertionAlgebra

/-!
# The physical term at a cut

The open Hamiltonian is the sum of the two internal Hamiltonians and
one hopping term. All disjoint commutations below use the even local
algebras and the CAR, including commutation with a suffix after the cut.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxInsertion
open AuxSplit AuxTile AuxRebuild AuxEndpoint AuxEnds CARTrace Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {L l m n r : ℕ}
  (c : Fin L → Spin → A) (U μ : ℝ)

/-- The kinetic term connecting the last site on the left to the first
site on the right. -/
def join (m : ℕ) : A :=
  if h : 0 < m ∧ m < L then -bond c ⟨m-1, by omega⟩ ⟨m,h.2⟩ else 0

theorem ham_split (hl : l < m) (hm : m < r) (hr : r ≤ L) :
    ham c U μ l r = ham c U μ l m + ham c U μ m r + join c m := by
  let B := fun a b => bonds L (range L) a b
  let x : Fin L := ⟨m-1, by omega⟩
  let y : Fin L := ⟨m, by omega⟩
  have hs : sites L l r = sites L l m ∪ sites L m r := by
    ext i
    simp only [sites, mem_filter, mem_univ, true_and, mem_union]
    omega
  have hd : Disjoint (sites L l m) (sites L m r) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2.1
  have hb : B l r = insert (x,y) (B l m ∪ B m r) := by
    ext ⟨i,j⟩
    simp only [B, bonds, mem_filter, mem_univ, true_and, mem_range, mem_insert,
      mem_union, Prod.mk.injEq, Fin.ext_iff, x, y]
    omega
  have he : Disjoint (B l m) (B m r) := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [B, bonds, mem_filter] at h₁ h₂
    omega
  have hn : (x,y) ∉ B l m ∪ B m r := by
    simp only [B, bonds, mem_filter, mem_union, x, y]
    omega
  have hj : join c m = -bond c x y := by rw [join, dite_eq_left (by omega)]
  dsimp only [B] at hb hn he
  unfold ham hamiltonian
  rw [hj, hs, hb, sum_insert hn, sum_union he]
  simp only [sum_union hd, smul_add]
  abel

variable [StarModule ℂ A]

private lemma bond_mem {i j : Fin L} (hi : i ∈ sites L l r) (hj : j ∈ sites L l r) :
    bond c i j ∈ localAlg c l r := by
  have h (s : Spin) : hop c i j s ∈ localAlg c l r :=
    hop_even (c := c) (S := (sites L l r : Set (Fin L))) (i := i) (j := j) hi hj s
  have h' (s : Spin) : hop c j i s ∈ localAlg c l r :=
    hop_even (c := c) (S := (sites L l r : Set (Fin L))) (i := j) (j := i) hj hi s
  exact add_mem (add_mem (h .up) (h .down)) (add_mem (h' .up) (h' .down))

theorem ham_mem (l r : ℕ) : ham c U μ l r ∈ localAlg c l r := by
  let R := localAlg c l r
  have hv (i : Fin L) (hi : i ∈ sites L l r) : interaction c i ∈ R := by
    have h (s : Spin) : num c i s - (1/2 : ℂ) • (1 : A) ∈ R :=
      sub_mem (hop_even (c := c) (S := (sites L l r : Set (Fin L))) (i := i) (j := i) hi hi s)
        (R.smul_mem (one_mem R) (1/2 : ℂ))
    exact mul_mem (h .up) (h .down)
  unfold ham hamiltonian
  refine sub_mem (sub_mem (add_mem (neg_mem (sum_mem fun e he => ?_))
    (R.smul_mem (sum_mem hv) _)) (R.smul_mem (sum_mem fun i hi => ?_) _))
      (R.smul_mem (sum_mem fun i hi => ?_) _)
  · apply bond_mem
    all_goals
      simp only [sites, bonds, mem_filter, mem_univ, true_and] at he ⊢
      omega
  · exact density_even (c := c) (S := (sites L l r : Set (Fin L))) (i := i) hi .charge
  · exact density_even (c := c) (S := (sites L l r : Set (Fin L))) (i := i) hi .spin

theorem join_mem (h : m < n) : join c m ∈ localAlg c 0 n := by
  unfold join
  split
  · apply neg_mem
    apply bond_mem <;> simp only [sites, mem_filter, mem_univ, true_and] <;> omega
  · exact zero_mem _

omit [StarRing A] [StarModule ℂ A] in
theorem deriv_add_ham (H K : A) (X : Mat A) :
    matrixDeriv (H + K) X = matrixDeriv H X + matrixDeriv K X := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, matrixDeriv_apply, deriv_apply, Ring.lie_def, add_mul, mul_add]
  module

omit [StarRing A] [StarModule ℂ A] in
theorem deriv_unit (K : A) : matrixDeriv K 1 = 0 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [matrixDeriv_apply, deriv_apply, Ring.lie_def, h]

variable {c}

private theorem deriv_disjoint (hc : CAR c) {a b : ℕ} {K : A} {X : Mat A}
    (hd : Disjoint (sites L l r : Set (Fin L)) (sites L a b : Set (Fin L)))
    (hh : K ∈ localAlg c l r) (hx : MatIn (localAlg c a b) X) :
    matrixDeriv K X = 0 := by
  apply Matrix.ext
  intro i j
  have h : Commute K (X i j) := even_comm hc hd hh (evenAlg_le (hx i j))
  rw [matrixDeriv_apply, deriv_apply, Ring.lie_def, h.eq, sub_self, smul_zero]
  rfl

private lemma adjacent (L l m r : ℕ) :
    Disjoint (sites L l m : Set (Fin L)) (sites L m r : Set (Fin L)) := by
  refine Set.disjoint_left.mpr fun i hi hj => ?_
  exact (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2.1

theorem join_suffix (hc : CAR c) (h : m < n) (r k : ℕ) :
    matrixDeriv (join c m) (rebuild c U (range L) n r k) = 0 :=
  deriv_disjoint hc (adjacent L 0 n r) (join_mem c h) (rebuild_mem c U _ n r k)

/-- Internal product rule with the extra derivation at the joining bond. -/
theorem deriv_split (hc : CAR c) (hl : l < m) (hm : m < r) (hr : r ≤ L)
    {X Y : Mat A} (hx : MatIn (localAlg c l m) X) (hy : MatIn (localAlg c m r) Y) :
    matrixDeriv (ham c U μ l r) (X * Y) =
      matrixDeriv (ham c U μ l m) X * Y + X * matrixDeriv (ham c U μ m r) Y +
      matrixDeriv (join c m) (X * Y) := by
  have hd := adjacent L l m r
  rw [ham_split c U μ hl hm hr, deriv_add_ham, deriv_add_ham, matrixDeriv_mul,
    matrixDeriv_mul (ham c U μ m r), deriv_disjoint hc hd (ham_mem c U μ l m) hy,
    deriv_disjoint hc hd.symm (ham_mem c U μ m r) hx, zero_mul, mul_zero, add_zero, zero_add]

end Hubbard.AuxInsertion

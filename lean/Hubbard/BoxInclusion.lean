module

public import Hubbard.ChainEmbedding

/-!
# The directed system of finite open boxes

An inclusion is evaluated by taking the representative of the smaller box
inside the larger box. Its algebraic rules follow by uniqueness of a
coherent lift at each larger radius.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable {k n m : ℕ} {I : Set ℤ}

/-- Canonical unital matrix embedding preserving the centred lattice coordinates. -/
def boxInclusion (h : k ≤ n) : Mat k →⋆ₐ[ℂ] Mat n where
  toFun A := boxLift A n
  map_one' := (boxLift_local 1).eq_of_eval (LocalAt.one k) (boxLift_eval _) h
  map_zero' := (boxLift_local 0).eq_of_eval (LocalAt.zero k) (boxLift_eval _) h
  map_add' A B := (boxLift_local (A+B)).eq_of_eval
    ((boxLift_local A).add (boxLift_local B)) (by simp) h
  map_mul' A B := (boxLift_local (A*B)).eq_of_eval
    ((boxLift_local A).mul (boxLift_local B)) (by simp) h
  commutes' z := by
    refine ((boxLift_local (algebraMap ℂ (Mat k) z)).eq_of_eval
      ((LocalAt.one k).smul z) ?_ h).trans (Algebra.algebraMap_eq_smul_one z).symm
    rw [boxLift_eval, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' A := (boxLift_local (star A)).eq_of_eval (boxLift_local A).adjoint (by simp) h

theorem boxInclusion_same (h : k ≤ n) (A : Mat k) : Same h A (boxInclusion h A) :=
  boxLift_same A h

theorem boxInclusion_eq_of_same {h : k ≤ n} {A : Mat k} {B : Mat n} (hm : Same h A B) :
    boxInclusion h A = B :=
  (boxInclusion_same h A).unique_right hm (car_chain _) ((car_chain _).reindex (centre h))

@[simp] theorem boxInclusion_annihilator (h : k ≤ n) (i : Fin (2*k+1)) (s : Spin) :
    boxInclusion h (annihilator i s) = annihilator (centre h i) s :=
  boxInclusion_eq_of_same (Matches.gen (Set.mem_univ i) s)

theorem boxInclusion_site (h : k ≤ n) {x : ℤ} (hx : x ∈ box k) (s : Spin) :
    boxInclusion h (annihilator (site k x) s) = annihilator (site n x) s :=
  boxInclusion_eq_of_same (same_gen h hx s)

@[simp] theorem boxEmbed_boxInclusion (h : k ≤ n) (A : Mat k) :
    boxEmbed n (boxInclusion h A) = boxEmbed k A :=
  (boxEmbed_same (boxInclusion_same h A)).symm

@[simp] theorem norm_boxInclusion (h : k ≤ n) (A : Mat k) :
    ‖boxInclusion h A‖ = ‖A‖ := by
  rw [← norm_boxEmbed n, boxEmbed_boxInclusion, norm_boxEmbed]

theorem boxInclusion_isometry (h : k ≤ n) : Isometry (boxInclusion h) := by
  refine isometry_iff_dist_eq.mpr fun A B => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_boxInclusion]

@[simp] theorem boxInclusion_self (A : Mat k) : boxInclusion le_rfl A = A :=
  boxLift_eval A

theorem boxInclusion_comp (h : k ≤ n) (g : n ≤ m) (A : Mat k) :
    boxInclusion g (boxInclusion h A) = boxInclusion (h.trans g) A := by
  apply boxEmbed_injective m
  rw [boxEmbed_boxInclusion, boxEmbed_boxInclusion, boxEmbed_boxInclusion]

theorem boxInclusion_mem (h : k ≤ n) {A : Mat k} (hA : A ∈ supp k I) :
    boxInclusion h A ∈ supp n I := by
  unfold supp alg at hA
  induction hA using StarAlgebra.adjoin_induction with
  | mem _ hg =>
    obtain ⟨i, hi, s, rfl⟩ := hg
    rw [boxInclusion_annihilator]
    apply gen_mem
    change pos (site n (pos i)) ∈ I
    rwa [pos_site (box_mono h (pos_mem i))]
  | algebraMap z => rw [AlgHomClass.commutes]; exact (supp n I).algebraMap_mem z
  | add _ _ _ _ ia ib => rw [map_add]; exact add_mem ia ib
  | mul _ _ _ _ ia ib => rw [map_mul]; exact mul_mem ia ib
  | star _ _ ia => rw [map_star]; exact star_mem ia

/-- A box lift with an explicit zero prefix. -/
def liftBox (k : ℕ) (A : Mat k) : Family :=
  fun n => if h : k ≤ n then boxInclusion h A else 0

theorem liftBox_apply (h : k ≤ n) (A : Mat k) : liftBox k A n = boxInclusion h A :=
  dite_eq_left h

@[simp] theorem liftBox_self (A : Mat k) : liftBox k A k = A := by
  rw [liftBox_apply le_rfl, boxInclusion_self]

theorem liftBox_mem {A : Mat k} (hA : A ∈ supp k I) (n : ℕ) :
    liftBox k A n ∈ supp n I := by
  by_cases h : k ≤ n
  · rw [liftBox_apply h]
    exact boxInclusion_mem h hA
  · rw [liftBox, dite_eq_right h]
    exact zero_mem _

theorem liftBox_local (k : ℕ) (A : Mat k) : LocalAt k (liftBox k A) where
  mem n _ := liftBox_mem (by rw [supp_box_top]; trivial) n
  same n hn m hm := by
    rw [liftBox_apply hn, liftBox_apply (hn.trans hm), ← boxInclusion_comp hn hm]
    exact boxInclusion_same hm _

theorem liftBox_quasi (k : ℕ) (A : Mat k) : Quasi (liftBox k A) :=
  Local.quasi ⟨k, liftBox_local k A⟩

@[simp] theorem ofQuasi_liftBox (k : ℕ) (A : Mat k) :
    ofQuasi (liftBox_quasi k A) = boxEmbed k A :=
  (boxLift_eq (liftBox_local k A) (liftBox_self A)).symm

theorem LocalAt.boxInclusion_eq {X : Family} (hx : LocalAt k X) (h : k ≤ n) :
    boxInclusion h (X k) = X n :=
  boxInclusion_eq_of_same (hx.same k le_rfl n h)

end Hubbard.Line

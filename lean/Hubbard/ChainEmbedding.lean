module

public import Hubbard.ChainGeneration
public import Hubbard.FockGeneration

/-!
# The finite matrix algebras inside the infinite chain

Every finite box matrix has a coherent lift because the local CAR algebra
is the full matrix algebra. The lifts agree on tails and induce canonical
isometric star algebra embeddings. The image of each quasi-local family
under these embeddings converges in the infinite-chain norm.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

open CARTrace Fock

variable {r n m : ℕ} {X Y : Family}

theorem supp_box_top (n : ℕ) : supp n (box n : Set ℤ) = ⊤ := by
  unfold supp
  have he : {i : Fin (2*n+1) | pos i ∈ (box n : Set ℤ)} = Set.univ :=
    Set.eq_univ_of_forall pos_mem
  rw [he, full_car]

theorem exists_box_lift (A : Mat n) : ∃ X : Family, LocalAt n X ∧ X n = A := by
  have hm : A ∈ supp n (box n : Set ℤ) := by rw [supp_box_top]; trivial
  obtain ⟨X, hx, he, _⟩ := local_lift hm
  exact ⟨X, hx, he⟩

/-- A coherent representative of a matrix from the radius-`n` box. -/
def boxLift (A : Mat n) : Family := (exists_box_lift A).choose

theorem boxLift_local (A : Mat n) : LocalAt n (boxLift A) :=
  (exists_box_lift A).choose_spec.1

@[simp] theorem boxLift_eval (A : Mat n) : boxLift A n = A :=
  (exists_box_lift A).choose_spec.2

theorem boxLift_same (A : Mat n) (hn : n ≤ m) : Same hn A (boxLift A m) := by
  simpa only [boxLift_eval] using (boxLift_local A).same n le_rfl m hn

theorem boxLift_quasi (A : Mat n) : Quasi (boxLift A) :=
  Local.quasi ⟨n, boxLift_local A⟩

theorem boxLift_eq {A : Mat n} (hx : LocalAt n X) (he : X n = A) :
    ofQuasi (boxLift_quasi A) = ofQuasi (Local.quasi (X := X) ⟨n,hx⟩) :=
  ofQuasi_congr _ _ ((eventually_ge_atTop n).mono fun _ hm =>
    (boxLift_local A).eq_of_eval hx ((boxLift_eval A).trans he.symm) hm)

/-- Canonical unital embedding of the *full* finite Fock matrix algebra. -/
def boxEmbed (n : ℕ) : Mat n →⋆ₐ[ℂ] ChainAlg where
  toFun A := ofQuasi (boxLift_quasi A)
  map_one' := (boxLift_eq (LocalAt.one n) rfl).trans ofQuasi_one
  map_zero' := (boxLift_eq (LocalAt.zero n) rfl).trans ofQuasi_zero
  map_add' A B := by
    refine (boxLift_eq ((boxLift_local A).add (boxLift_local B)) ?_).trans
      (ofQuasi_add (boxLift_quasi A) (boxLift_quasi B))
    simp
  map_mul' A B := by
    refine (boxLift_eq ((boxLift_local A).mul (boxLift_local B)) ?_).trans
      (ofQuasi_mul (boxLift_quasi A) (boxLift_quasi B))
    simp
  commutes' z := by
    refine (boxLift_eq ((LocalAt.one n).smul z) ?_).trans ?_
    · exact (Algebra.algebraMap_eq_smul_one z).symm
    · rw [ofQuasi_smul Quasi.one, ofQuasi_one, Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    refine (boxLift_eq (boxLift_local A).adjoint ?_).trans (ofQuasi_star (boxLift_quasi A))
    simp

theorem boxEmbed_eq (A : Mat n) :
    boxEmbed n A = ofQuasi (boxLift_quasi A) := rfl

theorem LocalAt.boxEmbed_eq (hx : LocalAt r X) (hn : r ≤ n) :
    boxEmbed n (X n) = ofQuasi (Local.quasi (X := X) ⟨r,hx⟩) :=
  boxLift_eq (hx.mono hn) rfl

theorem Local.boxEmbed_eventually (hx : Local X) :
    ∀ᶠ n in atTop, boxEmbed n (X n) = ofQuasi hx.quasi := by
  obtain ⟨r, hr⟩ := hx
  exact (eventually_ge_atTop r).mono fun _ hn => hr.boxEmbed_eq hn

@[simp] theorem boxEmbed_annihilator (n : ℕ) (k : Fin (2*n+1)) (s : Spin) :
    boxEmbed n (annihilator k s) = annihilate (pos k) s :=
  boxLift_eq (localAt_destroy (pos_mem k) s) (by simp [destroy])

@[simp] theorem boxEmbed_site {x : ℤ} (hx : x ∈ box n) (s : Spin) :
    boxEmbed n (annihilator (site n x) s) = annihilate x s := by
  rw [boxEmbed_annihilator, pos_site hx]

@[simp] theorem norm_boxEmbed (n : ℕ) (A : Mat n) : ‖boxEmbed n A‖ = ‖A‖ := by
  rw [boxEmbed_eq, (boxLift_local A).norm_ofQuasi_eq le_rfl, boxLift_eval]

theorem boxEmbed_isometry (n : ℕ) : Isometry (boxEmbed n) := by
  refine isometry_iff_dist_eq.mpr fun A B => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_boxEmbed]

theorem boxEmbed_injective (n : ℕ) : Function.Injective (boxEmbed n) :=
  (boxEmbed_isometry n).injective

theorem boxEmbed_same {hn : n ≤ m} {A : Mat n} {B : Mat m} (h : Same hn A B) :
    boxEmbed n A = boxEmbed m B := by
  have he := h.unique_right (boxLift_same A hn) (car_chain _)
    ((car_chain _).reindex (centre hn))
  rw [he]
  exact ((boxLift_local A).boxEmbed_eq hn).symm

/-- The radius-`n` box algebra consists exactly of observables supported on
its integer sites. -/
theorem range_boxEmbed (n : ℕ) : (boxEmbed n).range = alg annihilate (box n : Set ℤ) := by
  apply le_antisymm
  · rintro _ ⟨A,rfl⟩
    exact (boxLift_local A).mem_alg
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨i, hi, s, rfl⟩
    exact ⟨_, boxEmbed_site hi s⟩

/-- Quasi-local representatives approximate their limit through the canonical
box embeddings, with no choice of a subsequence. -/
theorem Quasi.tendsto_boxEmbed (hx : Quasi X) :
    Tendsto (fun n => boxEmbed n (X n)) atTop (𝓝 (ofQuasi hx)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, hy, h⟩ := hx (ε/3) (by positivity)
  have hd : dist (ofQuasi hy.quasi) (ofQuasi hx) ≤ ε/3 := by
    rw [dist_comm, dist_eq_norm, ← ofQuasi_sub]
    exact le_of_tendsto (hx.sub hy.quasi).tendsto_norm_ofQuasi h
  filter_upwards [h, hy.boxEmbed_eventually] with n hn he
  have hd' : dist (boxEmbed n (X n)) (ofQuasi hy.quasi) ≤ ε/3 := by
    rw [← he, (boxEmbed_isometry n).dist_eq, dist_eq_norm]
    exact hn
  exact (dist_triangle _ (ofQuasi hy.quasi) _).trans_lt
    ((add_le_add hd' hd).trans_lt (by linarith))

end Hubbard.Line

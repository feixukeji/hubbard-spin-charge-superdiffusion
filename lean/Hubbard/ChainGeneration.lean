module

public import Hubbard.LineAlgebra

/-!
# The CAR generators of the infinite chain

An observable localized at radius `r` is already a star polynomial in the
annihilators at the integer sites of that box. The uniqueness of the right
component of a finite CAR match ensures that the lifted polynomial represents
the prescribed family in every larger box.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line

open CARTrace Fock

variable {r : ℕ} {X : Family}

theorem localAt_destroy {x : ℤ} (hx : x ∈ box r) (s : Spin) :
    LocalAt r (destroy x s) := by
  constructor
  · intro n hn
    apply gen_mem
    change pos (site n x) ∈ box r
    rwa [pos_site (box_mono hn hx)]
  · exact fun _ hn _ hm => same_gen hm (box_mono hn hx) s

theorem LocalAt.eq_of_eval {Y : Family} (hx : LocalAt r X) (hy : LocalAt r Y)
    (he : X r = Y r) {n : ℕ} (hn : r ≤ n) : X n = Y n := by
  have hy' := hy.same r le_rfl n hn
  rw [← he] at hy'
  exact (hx.same r le_rfl n hn).unique_right hy' (car_chain _)
    ((car_chain _).reindex (centre hn))

/-- Lift each element of the finite local algebra, preserving its support. -/
theorem local_lift {A : Mat r} (ha : A ∈ supp r (box r : Set ℤ)) :
    ∃ Y : Family, ∃ hy : LocalAt r Y, Y r = A ∧
      ofQuasi (Local.quasi (X := Y) ⟨r, hy⟩) ∈ alg annihilate (box r : Set ℤ) := by
  unfold supp alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    exact ⟨destroy (pos i) s, localAt_destroy (pos_mem i) s, by simp [destroy],
      gen_mem (pos_mem i) s⟩
  | algebraMap z =>
    refine ⟨z • 1, (LocalAt.one _).smul z, ?_, ?_⟩
    · exact (Algebra.algebraMap_eq_smul_one z).symm
    · rw [ofQuasi_smul Quasi.one, ofQuasi_one]
      exact (alg annihilate _).smul_mem (one_mem _) z
  | add _ _ _ _ ih ih' =>
    obtain ⟨Y, hy, rfl, hm⟩ := ih
    obtain ⟨Z, hz, rfl, hn⟩ := ih'
    refine ⟨Y + Z, hy.add hz, rfl, ?_⟩
    rw [ofQuasi_add (Local.quasi (X := Y) ⟨r, hy⟩) (Local.quasi (X := Z) ⟨r, hz⟩)]
    exact add_mem hm hn
  | mul _ _ _ _ ih ih' =>
    obtain ⟨Y, hy, rfl, hm⟩ := ih
    obtain ⟨Z, hz, rfl, hn⟩ := ih'
    refine ⟨Y * Z, hy.mul hz, rfl, ?_⟩
    rw [ofQuasi_mul (Local.quasi (X := Y) ⟨r, hy⟩) (Local.quasi (X := Z) ⟨r, hz⟩)]
    exact mul_mem hm hn
  | star _ _ ih =>
    obtain ⟨Y, hy, rfl, hm⟩ := ih
    refine ⟨star Y, hy.adjoint, rfl, ?_⟩
    rw [ofQuasi_star (Local.quasi (X := Y) ⟨r, hy⟩)]
    exact star_mem hm

theorem LocalAt.mem_alg (hx : LocalAt r X) :
    ofQuasi (Local.quasi (X := X) ⟨r, hx⟩) ∈ alg annihilate (box r : Set ℤ) := by
  obtain ⟨Y, hy, he, hm⟩ := local_lift (hx.mem r le_rfl)
  have h := ofQuasi_congr (Local.quasi (X := X) ⟨r, hx⟩)
    (Local.quasi (X := Y) ⟨r, hy⟩)
    ((eventually_ge_atTop r).mono fun _ hn => hx.eq_of_eval hy he.symm hn)
  exact h.symm ▸ hm

theorem Local.mem_alg (hx : Local X) :
    ofQuasi hx.quasi ∈ alg annihilate Set.univ := by
  obtain ⟨r, hr⟩ := hx
  exact alg_mono (Set.subset_univ _) hr.mem_alg

/-- The integer-site CAR observables generate the whole C⋆-algebra. -/
theorem dense_car : Dense (alg annihilate Set.univ : Set ChainAlg) := by
  apply dense_local.mono
  rintro _ ⟨X, hx, rfl⟩
  exact hx.mem_alg

/-- A closed predicate on the infinite chain can be checked on the CAR
generators, scalars, and the three algebraic operations. -/
@[elab_as_elim] theorem ChainAlg.induction_on {P : ChainAlg → Prop} (x : ChainAlg)
    (closed : IsClosed {a | P a})
    (gen : ∀ i s, P (annihilate i s))
    (scalar : ∀ z : ℂ, P (algebraMap ℂ ChainAlg z))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P b → P (a*b))
    (adjoint : ∀ a, P a → P (star a)) : P x := by
  refine closure_minimal (s := (alg annihilate Set.univ : Set ChainAlg)) ?_ closed
    (dense_car x)
  intro a ha
  change a ∈ alg annihilate Set.univ at ha
  unfold alg at ha
  change P a
  induction ha using StarAlgebra.adjoin_induction with
  | mem y h =>
    obtain ⟨i, _, s, rfl⟩ := h
    exact gen i s
  | algebraMap z => exact scalar z
  | add a b _ _ ia ib => exact add a b ia ib
  | mul a b _ _ ia ib => exact mul a b ia ib
  | star a _ ia => exact adjoint a ia

end Hubbard.Line

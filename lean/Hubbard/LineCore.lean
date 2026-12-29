module

public import Hubbard.LocalFamily
public import Hubbard.CARTrace
public import Hubbard.FiniteOrbit
public import Hubbard.TraceBound
public import Hubbard.FiniteKMS

/-!
# The open chain and its quasi-local families

The inverse temperature is a parameter of the functional, independent of
the complex evolution parameter. The comparison norm is the operator norm
on each open box, with errors required to be small on the full tail.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Hubbard.Line
open Fock CARTrace

structure Model where
  β : ℝ
  U : ℝ
  μ : ℝ
  h : ℝ

variable (p : Model)

def H (n : ℕ) (S : Finset ℤ) : Mat n := ∑ i ∈ S, term n p.U p.μ p.h i

def conj (z : ℂ) (n : ℕ) (S : Finset ℤ) (X : Mat n) : Mat n :=
  exp (z • H p n S) * X * exp (-(z • H p n S))

def act (z : ℂ) (X : Family) : Family := fun n => conj p z n (box n) (X n)

/-- Gibbs expectation for any subcollection of interaction terms. -/
def expect (n : ℕ) (S : Finset ℤ) (X : Mat n) : ℂ := Thermal.gibbs p.β (H p n S) X

def finite (X : Family) (n : ℕ) : ℂ := expect p n (box n) (X n)

/-- The infinite expectation. Its convergence theorem is proved separately. -/
def omega (X : Family) : ℂ := limUnder atTop (finite p X)

/-- Approximability by coherent local observables, uniformly on a tail. -/
def Quasi (X : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : Family, Local Y ∧ ∀ᶠ n : ℕ in atTop, ‖X n - Y n‖ ≤ ε

variable {X Y : Family} {r n m : ℕ}

theorem Local.quasi (hx : Local X) : Quasi X := by
  intro ε hε
  exact ⟨X, hx, Eventually.of_forall fun n => by simpa using hε.le⟩

theorem LocalAt.norm_eq (hx : LocalAt r X) (hn : r ≤ n) (hm : n ≤ m) :
    ‖X n‖ = ‖X m‖ :=
  (hx.same n hn m hm).norm_eq (car_chain _) ((car_chain _).reindex (centre hm))

theorem Local.norm_eventually (hx : Local X) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in atTop, ‖X n‖ = M := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨‖X k‖, norm_nonneg _, (eventually_ge_atTop k).mono fun _ hn =>
    (hk.norm_eq le_rfl hn).symm⟩

theorem Quasi.bounded (hx : Quasi X) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖X n‖ ≤ M := by
  obtain ⟨Y, hy, h⟩ := hx 1 zero_lt_one
  obtain ⟨B, hB, hb⟩ := hy.norm_eventually
  refine ⟨1+B, by linarith, ?_⟩
  filter_upwards [h, hb] with k hk hk'
  exact (norm_le_norm_sub_add (X k) (Y k)).trans (add_le_add hk hk'.le)

end Hubbard.Line

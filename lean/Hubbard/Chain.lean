module

public import Hubbard.Fock
public import Hubbard.Continuity
public import Hubbard.Implement

/-! # Identities on finite Hubbard chains of arbitrary length -/

@[expose] public section
noncomputable section
namespace Hubbard.Chain

open Fock
open Unitary
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Space (L : ℕ) := Op (Fin L × Spin)

def openBonds (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun e => e.1.val + 1 = e.2.val)

def ringBonds (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun e => e.1.val + 1 = e.2.val ∨ (e.1.val + 1 = L ∧ e.2.val = 0))

variable {L : ℕ}

def parity (x : Fin L) : Bool := decide (x.val % 2 = 1)

theorem open_colouring (e : Fin L × Fin L) (he : e ∈ openBonds L) :
    parity e.1 ≠ parity e.2 := by
  have h := (Finset.mem_filter.mp he).2
  simp [parity]
  omega

theorem ring_colouring (hL : Even L) (e : Fin L × Fin L) (he : e ∈ ringBonds L) :
    parity e.1 ≠ parity e.2 := by
  obtain ⟨k, hk⟩ := hL
  have h := (Finset.mem_filter.mp he).2
  simp [parity]
  omega

/-- The open-box Hamiltonian in the occupation basis. -/
def H (L : ℕ) (U μ h : ℝ) : Space L :=
  hamiltonian annihilator Finset.univ (openBonds L) U μ h

def position (x : Fin L) : ℂ := (x.val : ℂ) + 1

def P (L : ℕ) (q : Channel) : Space L := polar annihilator q position

def J (L : ℕ) (q : Channel) : Space L :=
  ∑ e ∈ openBonds L, current annihilator q e.1 e.2

/-- Section 2.5 on an open interval. -/
theorem open_shiba (L : ℕ) (U μ h : ℝ) :
    hamiltonian (shiba annihilator parity) Finset.univ (openBonds L) U μ h =
      H L (-U) h μ :=
  hamiltonian_shiba _ _ (car_chain L) _ _ open_colouring U μ h

/-- Section 2.5 on an even ring. -/
theorem ring_shiba (hL : Even L) (U μ h : ℝ) :
    hamiltonian (shiba annihilator parity) Finset.univ (ringBonds L) U μ h =
      hamiltonian annihilator Finset.univ (ringBonds L) (-U) h μ :=
  hamiltonian_shiba _ _ (car_chain L) _ _ (ring_colouring hL) U μ h

theorem current_shiba (L : ℕ) :
    (∑ e ∈ openBonds L, spinCurrent (shiba annihilator parity) e.1 e.2) = J L .charge :=
  Finset.sum_congr rfl fun e he => Hubbard.current_shiba _ _ (car_chain L) (open_colouring e he)

theorem polarization_shiba (L : ℕ) :
    ∃ u : unitary (Space L),
      conjStarAlgAut ℂ _ u (P L .spin) = P L .charge := by
  obtain ⟨u, _, hs, _, _⟩ :=
    (car_chain L).shiba_conjugacy parity (openBonds L) open_colouring
  refine ⟨u, ?_⟩
  simp only [P, polar, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [polar, map_smul, density, hs]

private lemma unit_step (e : Fin L × Fin L) (he : e ∈ openBonds L) :
    position e.2 - position e.1 = 1 := by
  have h := (Finset.mem_filter.mp he).2
  unfold position
  rw [← h]
  push_cast
  ring

/-- The open-chain identity `𝒟P = J` of Section 3.1. -/
theorem polar_derivative (L : ℕ) (q : Channel) (U μ h : ℝ) :
    Complex.I • ⁅H L U μ h, P L q⁆ = J L q := by
  rw [H, P, (car_chain L).polar_derivative, J]
  exact Finset.sum_congr rfl fun e he => by rw [unit_step e he, one_smul]

/-- The operator identity for the open-chain contact term in Section 6.1. -/
theorem contact (L : ℕ) (q : Channel) :
    ⁅P L q, J L q⁆ = (Complex.I / 4) • ∑ e ∈ openBonds L, bond annihilator e.1 e.2 := by
  rw [P, J, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(car_chain L).polar_current, unit_step e he, mul_one]

theorem continuity (q : Channel) (z : Fin L) (U μ h : ℝ) :
    Complex.I • ⁅H L U μ h, density annihilator q z⁆ =
      ∑ e ∈ openBonds L, ((if e.2 = z then current annihilator q e.1 e.2 else 0) -
                          (if e.1 = z then current annihilator q e.1 e.2 else 0)) :=
  (car_chain L).continuity q z (openBonds L) U μ h

theorem total_conservation (L : ℕ) (q : Channel) (U μ h : ℝ) :
    Complex.I • ⁅H L U μ h, ∑ z : Fin L, density annihilator q z⁆ = 0 :=
  (car_chain L).total_conservation q (openBonds L) U μ h

end Hubbard.Chain

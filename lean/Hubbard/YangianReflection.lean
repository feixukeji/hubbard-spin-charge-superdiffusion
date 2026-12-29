module

public import Hubbard.YangianOpen
public import Hubbard.LineOpenChain
public import Mathlib.Data.Fin.Rev

/-!
# Reflection of the open physical chain and the endpoint overlap

The Gibbs state is compared using uniqueness of the normalised CAR trace,
without assuming a spatial symmetry of a limiting state.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Fock CARTrace Spin

variable {L : ℕ} (d : Fin L → Spin → Chain.Space L)

abbrev Same (X Y : Chain.Space L) := Matches annihilator d Set.univ X Y

theorem same_hop (x y : Fin L) (s : Spin) :
    Same d (hop annihilator x y s) (hop d x y s) :=
  (Matches.gen (Set.mem_univ x) s).star.mul (Matches.gen (Set.mem_univ y) s)

theorem same_spin (x : Fin L) : Same d (spinZ annihilator x) (spinZ d x) :=
  ((same_hop d x x up).sub (same_hop d x x down)).smul _

theorem same_H (U μ f : ℝ) :
    Same d (Chain.H L U μ f)
      (hamiltonian d Finset.univ (Chain.openBonds L) U μ f) := by
  rw [Chain.H, hamiltonian, hamiltonian]
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum ?_) _)
  · rintro ⟨a,b⟩ _
    exact ((same_hop d a b up).add (same_hop d a b down)).add
      ((same_hop d b a up).add (same_hop d b a down))
  · intro a _
    have h (s : Spin) := (same_hop d a a s).sub (Matches.one.smul (1/2))
    exact (h up).mul (h down)
  · intro a _
    exact (((same_hop d a a up).add (same_hop d a a down)).sub Matches.one).smul _
  · exact fun i _ => same_spin d i

def revCAR (i : Fin L) := annihilator i.rev

theorem revCAR_car (L : ℕ) : CAR (revCAR (L := L)) :=
  (car_chain L).reindex Fin.revPerm.toEmbedding

lemma revCAR_bonds (L : ℕ) :
    (∑ e ∈ Chain.openBonds L, bond revCAR e.1 e.2) =
      ∑ e ∈ Chain.openBonds L, bond annihilator e.1 e.2 := by
  have hmem (e) (he : e ∈ Chain.openBonds L) : (e.2.rev,e.1.rev) ∈ Chain.openBonds L := by
    have h := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Fin.val_rev]
    omega
  refine Finset.sum_bij' (fun e _ => (e.2.rev,e.1.rev)) (fun e _ => (e.2.rev,e.1.rev))
    hmem hmem (fun e _ => by simp) (fun e _ => by simp) ?_
  intro e _
  change bond annihilator e.1.rev e.2.rev = bond annihilator e.2.rev e.1.rev
  rw [bond, bond, add_comm]

lemma sum_rev {B : Type*} [AddCommMonoid B] (g : Fin L → B) :
    ∑ i : Fin L, g i.rev = ∑ i, g i := Equiv.sum_comp Fin.revPerm g

theorem revCAR_H (L : ℕ) (U μ f : ℝ) :
    hamiltonian revCAR Finset.univ (Chain.openBonds L) U μ f = Chain.H L U μ f := by
  have h₁ (i : Fin L) : interaction revCAR i = interaction annihilator i.rev := rfl
  have h₂ (i : Fin L) : charge revCAR i = charge annihilator i.rev := rfl
  have h₃ (i : Fin L) : spinZ revCAR i = spinZ annihilator i.rev := rfl
  simp only [Chain.H, hamiltonian, revCAR_bonds, h₁, h₂, h₃, sum_rev]

theorem reflection_spin (β U μ f : ℝ) (i j : Fin L) :
    Thermal.gibbs β (Chain.H L U μ f) (spinZ annihilator i * spinZ annihilator j) =
      Thermal.gibbs β (Chain.H L U μ f) (spinZ annihilator i.rev * spinZ annihilator j.rev) := by
  have h := (same_H revCAR U μ f).gibbs_eq ((same_spin revCAR i).mul (same_spin revCAR j))
    (car_chain _) (revCAR_car _) β
  rw [revCAR_H] at h
  exact h

theorem position_rev (i : Fin (L+1)) :
    Chain.position i.rev - Chain.position i = (L:ℂ) - 2 * (i.val:ℂ) := by
  have hv : i.rev.val + i.val = L := by rw [Fin.val_rev]; omega
  have hv' : (i.rev.val:ℂ) + (i.val:ℂ) = (L:ℂ) := by exact_mod_cast hv
  rw [Chain.position, Chain.position, ← hv']
  ring

theorem polar_reflection (L : ℕ) (β U μ f : ℝ) :
    -Thermal.gibbs β (Chain.H (L+1) U μ f)
      (Chain.P (L+1) .spin * (spinZ annihilator 0 - spinZ annihilator (Fin.last L))) =
    ∑ i : Fin (L+1), ((L:ℂ) - 2*(i.val:ℂ)) *
      Thermal.gibbs β (Chain.H (L+1) U μ f) (spinZ annihilator i * spinZ annihilator 0) := by
  let G := Thermal.gibbs β (Chain.H (L+1) U μ f)
  let S : Fin (L+1) → Chain.Space (L+1) := spinZ annihilator
  have hp (j : Fin (L+1)) :
      G (Chain.P (L+1) .spin * S j) =
        ∑ i : Fin (L+1), Chain.position i * G (S i * S j) := by
    simp only [G, S, Chain.P, polar, density, Thermal.gibbs, Finset.sum_mul,
      Finset.mul_sum, Matrix.trace_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hr : G (Chain.P (L+1) .spin * S (Fin.last L)) =
      ∑ i : Fin (L+1), Chain.position i.rev * G (S i * S 0) := by
    rw [hp, ← sum_rev (fun i => Chain.position i * G (S i * S (Fin.last L)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := reflection_spin β U μ f i.rev (Fin.last L)
    rw [Fin.rev_rev, Fin.rev_last] at h
    exact congrArg (Chain.position i.rev * ·) h
  have hsub (X Y : Chain.Space (L+1)) : G (X - Y) = G X - G Y := by
    rw [show G = Thermal.gibbs β (Chain.H (L+1) U μ f) from rfl, Thermal.gibbs, mul_sub,
      Matrix.trace_sub, sub_div]
    rfl
  change -G (Chain.P (L+1) .spin * (S 0 - S (Fin.last L))) = _
  rw [mul_sub, hsub, neg_sub, hr, hp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, position_rev]

/-- The second equality of (finiteedge), including division by the length. -/
theorem finiteedge_weighted (L : ℕ) (β : ℝ) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    Thermal.gibbs β (Chain.H (L+1) U μ 0)
      (Chain.J (L+1) .spin * openY (L+1) (fun _ => 1) U) / ((L:ℂ)+1) =
      (2 / (U:ℂ)) * ∑ i : Fin (L+1), (((L:ℂ) - 2*(i.val:ℂ)) / ((L:ℂ)+1)) *
        Thermal.gibbs β (Chain.H (L+1) U μ 0) (spinZ annihilator i * spinZ annihilator 0) := by
  rw [finiteedge _ _ hU, neg_mul, ← mul_neg, polar_reflection, mul_div_assoc, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Hubbard.Yangian

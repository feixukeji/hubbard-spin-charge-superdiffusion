module

public import Hubbard.SectorWeightHalves
public import Hubbard.LineSegment

/-!
# Cutting and restoring the two bonds of the physical even ring

Both missing hopping terms commute with each total. Each has operator
norm at most two, also for the oppositely oriented bonds of a two-site ring.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Fock Line Thermal

variable {m n L : ℕ} (s q : Bool) (p : Model)

theorem sum_openBonds_add {A : Type*} [AddCommMonoid A] (f : Fin (m+n) → Fin (m+n) → A)
    {a : Fin m} {b : Fin n} (ha : a.val+1 = m) (hb : b.val = 0) :
    (∑ e ∈ Chain.openBonds (m+n), f e.1 e.2) =
      ((∑ e ∈ Chain.openBonds m, f (Fin.castAdd n e.1) (Fin.castAdd n e.2)) +
       (∑ e ∈ Chain.openBonds n, f (Fin.natAdd m e.1) (Fin.natAdd m e.2))) +
       f (Fin.castAdd n a) (Fin.natAdd m b) := by
  have h1 (i : Fin m) (j : Fin n) :
      (Fin.castAdd n i).val + 1 = (Fin.natAdd m j).val ↔ i = a ∧ j = b := by
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff]
    omega
  have h2 (i : Fin n) (j : Fin m) :
      (Fin.natAdd m i).val + 1 ≠ (Fin.castAdd n j).val := by
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h3 (i j : Fin n) :
      (Fin.natAdd m i).val + 1 = (Fin.natAdd m j).val ↔ i.val + 1 = j.val := by
    simp only [Fin.val_natAdd]
    omega
  simp only [Chain.openBonds, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add (a := m) (b := n), h1, h2, h3,
    ite_false, Finset.sum_add_distrib, Finset.sum_const_zero, zero_add]
  have cross : (∑ i : Fin m, ∑ j : Fin n, if i = a ∧ j = b then
        f (Fin.castAdd n i) (Fin.natAdd m j) else 0) = f (Fin.castAdd n a) (Fin.natAdd m b) := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun i _ hi => by simp [hi])]
    simp
  rw [cross]
  simp only [Fin.val_castAdd]
  abel

theorem open_halves {a b : Fin n} (ha : a.val+1 = n) (hb : b.val = 0) :
    Chain.H (n+n) p.U p.μ p.h = splitH p n - bond annihilator (first n a) (second n b) := by
  simp only [Chain.H, splitH, halfH, hamiltonian]
  rw [sum_openBonds_add (bond annihilator) ha hb,
    Fin.sum_univ_add (interaction annihilator), Fin.sum_univ_add (charge annihilator),
    Fin.sum_univ_add (spinZ annihilator), smul_add, smul_add, smul_add]
  have h1 (e : Fin n → Fin (n+n)) (i : Fin n) :
      interaction (fun j => annihilator (e j)) i = interaction annihilator (e i) := rfl
  have h2 (e : Fin n → Fin (n+n)) (i : Fin n) :
      charge (fun j => annihilator (e j)) i = charge annihilator (e i) := rfl
  have h3 (e : Fin n → Fin (n+n)) (i : Fin n) :
      spinZ (fun j => annihilator (e j)) i = spinZ annihilator (e i) := rfl
  have h4 (e : Fin n → Fin (n+n)) (i j : Fin n) :
      bond (fun k => annihilator (e k)) i j = bond annihilator (e i) (e j) := rfl
  have e1 (i : Fin n) : first n i = Fin.castAdd n i := rfl
  have e2 (i : Fin n) : second n i = Fin.natAdd n i := rfl
  simp only [h1, h2, h3, h4, e1, e2]
  abel

theorem ring_halves {a b : Fin n} (ha : a.val+1 = n) (hb : b.val = 0) :
    ringH p (n+n) = splitH p n - bond annihilator (first n a) (second n b) -
      bond annihilator (second n a) (first n b) := by
  have ha' : (second n a).val + 1 = n+n := by
    change n + a.val + 1 = n + n
    omega
  have hb' : (first n b).val = 0 := hb
  rw [ringH, ring_eq_open_bond ha' hb']
  exact congrArg (fun H => H - bond annihilator (second n a) (first n b)) (open_halves p ha hb)

theorem split_norm (hn : 0 < n) : ‖splitH p n - ringH p (n+n)‖ ≤ 4 := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨0, hn⟩
  have he (i j : Fin n) : first n i ≠ second n j :=
    fun h => Set.disjoint_left.mp (halves_disjoint n) (Set.mem_range_self i) ⟨j, h.symm⟩
  rw [ring_halves p (a := a) (b := b) (by dsimp [a]; omega) rfl, ← sub_add_eq_sub_sub,
    sub_sub_cancel]
  exact (norm_add_le _ _).trans ((add_le_add (norm_bond_le_two (he a b))
    (norm_bond_le_two (Ne.symm (he b a)))).trans (by norm_num))

include p in
theorem bond_comm (i j : Fin L) :
    Commute (bond annihilator i j) (zeroProjection s q L) := by
  have h := (projection_comm s q p (∅ : Finset (Fin L × Fin L)) 0).sub_left
    (projection_comm s q p {(i,j)} 0)
  have he : hamiltonian annihilator Finset.univ ∅ p.U p.μ p.h -
      hamiltonian annihilator Finset.univ {(i,j)} p.U p.μ p.h = bond annihilator i j := by
    simp only [hamiltonian, Finset.sum_empty, Finset.sum_singleton]
    abel
  rw [he] at h
  exact h

theorem split_comm (hn : 0 < n) : Commute (splitH p n) (zeroProjection s q (n+n)) := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨0, hn⟩
  have he := ring_halves p (a := a) (b := b) (by dsimp [a]; omega) rfl
  have hp := ((zeroProjection_comm s q p (n+n)).add_left
    (bond_comm s q p (second n a) (first n b))).add_left (bond_comm s q p (first n a) (second n b))
  rwa [he, sub_add_cancel, sub_add_cancel] at hp

theorem split_self (n : ℕ) : star (splitH p n) = splitH p n := by
  rw [splitH, star_add, halfH, halfH,
    ((car_chain (n+n)).reindex (first n)).hamiltonian_selfAdjoint,
    ((car_chain (n+n)).reindex (second n)).hamiltonian_selfAdjoint]

/-- Polynomial lower bound for one or both zero longitudinal totals on
every nonempty even ring, with arbitrary field in an unconstrained channel. -/
theorem zeroProjection_lower (hβ : 0 ≤ p.β) (hh : s = true → p.h = 0)
    (hμ : q = true → p.μ = 0) {L : ℕ} [NeZero L] (hL : Even L) :
    Real.exp (-(8*p.β)) / ((L:ℝ)+1)^2 ≤ (ringExpect p (zeroProjection s q L)).re := by
  obtain ⟨n, rfl⟩ := hL
  have hn : 0 < n := by have := NeZero.ne (n+n); omega
  have hg := gibbs_perturbation hβ (zeroProjection_self s q (n+n))
    (zeroProjection_sq s q (n+n)) (split_self p n)
    ((car_chain (n+n)).hamiltonian_selfAdjoint _ _ _ _ _) (split_comm s q p hn)
    (zeroProjection_comm s q p (n+n)) (split_norm p hn)
  apply le_trans _ hg
  apply le_trans _ (mul_le_mul_of_nonneg_left (split_lower s q p hh hμ n) (Real.exp_pos _).le)
  rw [Nat.cast_add, ← two_mul, show -(2*p.β*4) = -(8*p.β) by ring, ← mul_div_assoc, mul_one]

end Hubbard.Sector

module

public import Hubbard.SectorWeightCut
public import Hubbard.SectorWeightPositive

/-!
# Isolating a polarized block at the end of a ring

Restoring both bonds costs at most the same fixed factor as for two
equal halves. The rank-one witness will be the entire two-site block
in the prescribed polarization, with both totals zero in the remainder.
-/

@[expose] public section
noncomputable section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Fock Line Thermal

variable {m n L : ℕ} (j : Channel) (p : Model)

def leftPart (m n : ℕ) : Fin m ↪ Fin (m+n) where
  toFun := Fin.castAdd n
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (m+n) => i.val) h)

def rightPart (m n : ℕ) : Fin n ↪ Fin (m+n) where
  toFun := Fin.natAdd m
  inj' := by
    intro i k h
    have h' : m+i.val = m+k.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel h')

theorem parts_disjoint (m n : ℕ) :
    Disjoint (Set.range (leftPart m n)) (Set.range (rightPart m n)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨k,hk⟩
  have he : m+k.val = i.val := congrArg Fin.val hk
  omega

def partsH (m n : ℕ) := halfH p (leftPart m n) + halfH p (rightPart m n)

theorem parts_self (m n : ℕ) : star (partsH p m n) = partsH p m n := by
  have hs {k : ℕ} (e : Fin k ↪ Fin (m+n)) : star (halfH p e) = halfH p e :=
    ((car_chain (m+n)).reindex e).hamiltonian_selfAdjoint _ _ _ _ _
  rw [partsH, star_add, hs, hs]

theorem label_parts (t : Edge.Conf (m+n)) :
    label true true id t =
      label true true (leftPart m n) t + label true true (rightPart m n) t :=
  Prod.ext (Fin.sum_univ_add (siteValue .spin t)) (Fin.sum_univ_add (siteValue .charge t))

theorem polarized_parts_le (m n : ℕ) :
    halfP true true (leftPart m n) (target j) * halfP true true (rightPart m n) 0 ≤
    polarized j (m+n) := by
  rw [halfP, halfP, polarized, projection_diag, projection_diag, projection_physical,
    Matrix.diagonal_mul_diagonal, Matrix.le_iff, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro t
  simp only [Pi.zero_apply, label_parts, sub_nonneg]
  by_cases h : label true true (leftPart m n) t = target j
  · by_cases h' : label true true (rightPart m n) t = 0
    · simp [h, h']
    · simp [h, h']
  · simp [h]
    split <;> simp

theorem parts_weight_ge (m n : ℕ) :
    (weight true true m p.β p.U p.μ p.h (target j)).re *
    (weight true true n p.β p.U p.μ p.h 0).re ≤
      (gibbs p.β (partsH p m n) (polarized j (m+n))).re := by
  apply le_trans _ (gibbs_mono p.β (parts_self p m n) (polarized_parts_le j m n))
  rw [partsH, gibbs_split (parts_disjoint m n) (halfH_mem p _) (halfH_mem p _)
    (halfP_mem true true _ _) (halfP_mem true true _ _),
    half_expect, half_expect, Complex.mul_re,
    ← (Complex.nonneg_iff.mp (weight_nonneg true true m p.β p.U p.μ p.h (target j))).2,
    zero_mul, sub_zero]

theorem open_parts {a : Fin m} {b : Fin n} (ha : a.val+1 = m) (hb : b.val = 0) :
    Chain.H (m+n) p.U p.μ p.h = partsH p m n - bond annihilator (leftPart m n a) (rightPart m n b) := by
  simp only [Chain.H, partsH, halfH, hamiltonian]
  rw [sum_openBonds_add (bond annihilator) ha hb,
    Fin.sum_univ_add (interaction annihilator), Fin.sum_univ_add (charge annihilator),
    Fin.sum_univ_add (spinZ annihilator), smul_add, smul_add, smul_add]
  have h1 {k : ℕ} (e : Fin k → Fin (m+n)) (i : Fin k) :
      interaction (fun j => annihilator (e j)) i = interaction annihilator (e i) := rfl
  have h2 {k : ℕ} (e : Fin k → Fin (m+n)) (i : Fin k) :
      charge (fun j => annihilator (e j)) i = charge annihilator (e i) := rfl
  have h3 {k : ℕ} (e : Fin k → Fin (m+n)) (i : Fin k) :
      spinZ (fun j => annihilator (e j)) i = spinZ annihilator (e i) := rfl
  have h4 {k : ℕ} (e : Fin k → Fin (m+n)) (i j : Fin k) :
      bond (fun k => annihilator (e k)) i j = bond annihilator (e i) (e j) := rfl
  have e1 (i : Fin m) : leftPart m n i = Fin.castAdd n i := rfl
  have e2 (i : Fin n) : rightPart m n i = Fin.natAdd m i := rfl
  simp only [h1, h2, h3, h4, e1, e2]
  abel

theorem ring_parts {a c : Fin m} {b d : Fin n} (ha : a.val+1 = m) (hb : b.val = 0)
    (hc : c.val = 0) (hd : d.val+1 = n) :
    ringH p (m+n) = partsH p m n - bond annihilator (leftPart m n a) (rightPart m n b) -
      bond annihilator (rightPart m n d) (leftPart m n c) := by
  have hd' : (rightPart m n d).val + 1 = m+n := by
    change m + d.val + 1 = m+n
    omega
  have hc' : (leftPart m n c).val = 0 := hc
  rw [ringH, ring_eq_open_bond hd' hc']
  exact congrArg (fun H => H - bond annihilator (rightPart m n d) (leftPart m n c))
    (open_parts p ha hb)

theorem polarized_bond_comm (i k : Fin L) :
    Commute (bond annihilator i k) (polarized j L) := by
  let r : Model := ⟨0, 0, 0, 0⟩
  have h := (projection_comm true true r (∅ : Finset (Fin L × Fin L)) (target j)).sub_left
    (projection_comm true true r {(i,k)} (target j))
  have he : hamiltonian annihilator Finset.univ ∅ r.U r.μ r.h -
      hamiltonian annihilator Finset.univ {(i,k)} r.U r.μ r.h = bond annihilator i k := by
    simp only [hamiltonian, Finset.sum_empty, Finset.sum_singleton]
    abel
  rw [he] at h
  exact h

theorem restore_parts (hβ : 0 ≤ p.β) (hm : 0 < m) (hn : 0 < n) :
    Real.exp (-(8*p.β)) * (gibbs p.β (partsH p m n) (polarized j (m+n))).re ≤
      (ringExpect p (polarized j (m+n))).re := by
  let a : Fin m := ⟨m-1, by omega⟩
  let b : Fin n := ⟨0, hn⟩
  let c : Fin m := ⟨0, hm⟩
  let d : Fin n := ⟨n-1, by omega⟩
  have he := ring_parts p (a := a) (b := b) (c := c) (d := d)
    (by dsimp [a]; omega) rfl rfl (by dsimp [d]; omega)
  have hn' (i : Fin m) (k : Fin n) : leftPart m n i ≠ rightPart m n k :=
    fun h => Set.disjoint_left.mp (parts_disjoint m n) (Set.mem_range_self i) ⟨k,h.symm⟩
  have hbound : ‖partsH p m n - ringH p (m+n)‖ ≤ 4 := by
    rw [he, ← sub_add_eq_sub_sub, sub_sub_cancel]
    exact (norm_add_le _ _).trans ((add_le_add (norm_bond_le_two (hn' a b))
      (norm_bond_le_two (Ne.symm (hn' c d)))).trans (by norm_num))
  have hc : Commute (partsH p m n) (polarized j (m+n)) := by
    have hp := ((polarized_comm j p (m+n)).add_left
      (polarized_bond_comm j (rightPart m n d) (leftPart m n c))).add_left
      (polarized_bond_comm j (leftPart m n a) (rightPart m n b))
    rwa [he, sub_add_cancel, sub_add_cancel] at hp
  rw [show -(8*p.β) = -(2*p.β*4) by ring]
  exact gibbs_perturbation hβ (polarized_self j _) (polarized_sq j _) (parts_self p m n)
    ((car_chain (m+n)).hamiltonian_selfAdjoint _ _ _ _ _) hc (polarized_comm j p _) hbound

end Hubbard.Sector

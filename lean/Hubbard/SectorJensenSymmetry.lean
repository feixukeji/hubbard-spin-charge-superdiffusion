module

public import Hubbard.SectorJensenCasimir

/-!
# Translation and fermion parity for the two Casimirs

A translation by an odd site multiplies both charge ladders by minus
one. The signs cancel before adding the longitudinal square.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Fock Line Yangian Spin

variable {L : ℕ}

theorem flip_ladder (j : Channel) (L : ℕ) (s : Spin) :
    flip L (ladder (angularCAR j L) s) = ladder (angularCAR j L) s := by
  rw [ladder,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases j <;> cases s <;> cases h : Chain.parity i <;>
    simp only [S,E,angularCAR,opp,shiba,h,Bool.false_eq_true,ite_false,ite_true,map_mul,
      map_star,map_neg,flip_gen,star_neg,neg_neg,star_star,neg_mul,mul_neg]

theorem flip_casimir (j : Channel) (L : ℕ) :
    flip L (casimir j L) = casimir j L := by
  simp only [casimir,transverse,map_add,map_mul,map_star,flip_total,flip_ladder]

theorem parity_add (hL : Even L) (i a : Fin L) :
    Chain.parity (i+a) = if Chain.parity a then !(Chain.parity i) else Chain.parity i := by
  obtain ⟨m,hm⟩ := hL
  cases ha : Chain.parity a <;> cases hi : Chain.parity i <;>
    simp [Chain.parity,Fin.val_add_eq_ite] at ha hi ⊢ <;> split <;> omega

variable [NeZero L]

open Classical in
theorem ladder_shift (j : Channel) (hL : Even L) (a : Fin L) (s : Spin) :
    ringShift a (ladder (angularCAR j L) s) =
      if j = .charge ∧ Chain.parity a = true then -ladder (angularCAR j L) s
      else ladder (angularCAR j L) s := by
  have hs : (∑ i, S (angularCAR j L) (i+a) s) = ladder (angularCAR j L) s :=
    Equiv.sum_comp (Equiv.addRight a) (fun i => S (angularCAR j L) i s)
  conv_lhs => rw [ladder,map_sum]
  rw [← hs]
  split
  · rename_i h
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨rfl,ha⟩ := h
    cases s <;> cases hi : Chain.parity i <;>
      simp [S,E,angularCAR,opp,shiba,map_star,parity_add hL i a,ha,hi]
  · rename_i h
    refine Finset.sum_congr rfl fun i _ => ?_
    cases j <;> cases s <;> cases ha : Chain.parity a <;> cases hi : Chain.parity i <;>
      simp [S,E,angularCAR,opp,shiba,map_star,parity_add hL i a,ha,hi] at h ⊢

theorem casimir_shift (j : Channel) (hL : Even L) (a : Fin L) :
    ringShift a (casimir j L) = casimir j L := by
  simp only [casimir,transverse,map_add,map_mul,map_star,total_shift,ladder_shift j hL]
  split <;> simp

end Hubbard.Sector

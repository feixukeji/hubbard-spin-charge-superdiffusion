module

public import Hubbard.SectorJensenSpin

/-!
# Both physical Casimirs on a Hubbard ring

The normalization is four times the usual squared angular momentum.
The charge ladder uses the staggered Shiba CAR family. Commutation with
the two longitudinal totals holds for every length. Evenness is needed
for the charge symmetry of the closing bond.
-/

@[expose] public section
noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Fock Line

variable {L : ℕ}

def angularCAR (j : Channel) (L : ℕ) : Fin L → Spin → Chain.Space L :=
  match j with
  | .spin => annihilator
  | .charge => shiba annihilator Chain.parity

theorem angularCAR_car (j : Channel) (L : ℕ) : CAR (angularCAR j L) := by
  cases j
  · exact car_chain _
  · exact (car_chain _).shiba _

def casimir (j : Channel) (L : ℕ) : Chain.Space L :=
  let Z := total true j (annihilator (L := L))
  let T := transverse (angularCAR j L)
  star Z * Z + (T + T)

theorem casimir_self (j : Channel) (L : ℕ) : star (casimir j L) = casimir j L := by
  simp only [casimir,star_add,star_mul,star_star,star_transverse]

theorem casimir_ge (j : Channel) (L : ℕ) :
    let Z := total true j (annihilator (L := L))
    star Z * Z ≤ casimir j L :=
  le_add_of_nonneg_right (add_nonneg (transverse_nonneg _) (transverse_nonneg _))

theorem total_self (j : Channel) (L : ℕ) :
    star (total true j (annihilator (L := L))) = total true j annihilator := by
  cases j <;> simp only [total,ite_true,density,spinZ,charge,num,hop,star_smul,
    star_ofNat,star_div₀,star_sum,star_add,star_sub,star_one,star_mul,star_star]

theorem total_total (j k : Channel) (b : Bool) (L : ℕ) :
    Commute (total true j (annihilator (L := L))) (total b k annihilator) := by
  have ht (s : Bool) (i : Channel) : total s i (annihilator (L := L)) =
      Matrix.diagonal (fun t => (value s i id t : ℂ)) := total_diag s i id
  rw [ht,ht,Commute,SemiconjBy,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  exact mul_comm _ _

theorem transverse_total (j k : Channel) (b : Bool) (L : ℕ) :
    Commute (transverse (angularCAR j L)) (total b k annihilator) := by
  rw [total]
  split
  · apply Commute.smul_right
    apply Commute.symm
    have hz := transverse_Z (angularCAR_car j L)
    have hq := transverse_charge (angularCAR_car j L)
    cases j
    · cases k
      · exact hz
      · exact hq
    · simp only [angularCAR,spinZ_shiba _ _ (car_chain L),
        charge_shiba _ _ (car_chain L)] at hz hq
      cases k
      · exact hq
      · exact hz
  · exact Commute.zero_right _

theorem casimir_total (j k : Channel) (b : Bool) (L : ℕ) :
    Commute (casimir j L) (total b k annihilator) := by
  simp only [casimir,total_self]
  have hz := total_total j k b L
  have ht := transverse_total j k b L
  exact (hz.mul_left hz).add_left (ht.add_left ht)

theorem casimir_zeroProjection (j : Channel) (s q : Bool) (L : ℕ) :
    Commute (casimir j L) (zeroProjection s q L) :=
  (pick_comm L _ (casimir_total j .spin s L)).mul_right
    (pick_comm L _ (casimir_total j .charge q L))

theorem casimir_comm (j : Channel) (p : Model) (hL : Even L) :
    Commute (ringH p L) (casimir j L) := by
  have hz : Commute (ringH p L) (total true j annihilator) := total_comm true j p _
  have ht : Commute (ringH p L) (transverse (angularCAR j L)) := by
    cases j
    · exact transverse_H (car_chain L) _ _ _ _
    · have h := transverse_H ((car_chain L).shiba Chain.parity) (Chain.ringBonds L)
        (-p.U) p.h p.μ
      rw [Chain.ring_shiba hL,neg_neg] at h
      exact h
  simp only [casimir,total_self]
  exact (hz.mul_right hz).add_right (ht.add_right ht)

end Hubbard.Sector

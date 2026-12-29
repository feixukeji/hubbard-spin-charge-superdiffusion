module

public import Hubbard.SectorJensenParity
public import Hubbard.YangianDY

/-! # Squared transverse spin of a finite CAR family -/

@[expose] public section
noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Fock Yangian Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : ℕ} {c : Fin L → Spin → Chain.Space L}

def ladder (c : Fin L → Spin → Chain.Space L) (s : Spin) := ∑ x, S c x s

def transverse (c : Fin L → Spin → Chain.Space L) :=
  ladder c up * ladder c down + ladder c down * ladder c up

theorem star_ladder (c : Fin L → Spin → Chain.Space L) (s : Spin) :
    star (ladder c s) = ladder c (opp s) := by
  simp only [ladder,star_sum,S,E,star_mul,star_star,opp_opp]

theorem star_transverse (c : Fin L → Spin → Chain.Space L) :
    star (transverse c) = transverse c := by
  simp only [transverse,star_add,star_mul,star_ladder,opp]

theorem transverse_nonneg (c : Fin L → Spin → Chain.Space L) : 0 ≤ transverse c := by
  have h (s : Spin) := star_mul_self_nonneg (ladder c s)
  simpa only [star_ladder,opp,transverse] using add_nonneg (h down) (h up)

theorem ladder_Z (hc : CAR c) (s : Spin) :
    ⁅∑ i, spinZ c i, ladder c s⁆ =
      if s = up then ladder c s else -ladder c s := by
  have h (x : Fin L) :
      ⁅∑ i, spinZ c i, S c x s⁆ = if s = up then S c x s else -S c x s := by
    have hk (i : Fin L) :
        ⁅spinZ c i, S c x s⁆ =
          if i = x then (if s = up then S c x s else -S c x s) else 0 := by
      by_cases hi : i = x <;> cases s <;>
        simp [spinZ,smul_lie,sub_lie,num_S hc,opp,hi] <;> module
    rw [sum_lie]
    simp [hk]
  rw [ladder,lie_sum]
  simp only [h]
  split <;> simp_all [Finset.sum_neg_distrib]

theorem transverse_Z (hc : CAR c) : Commute (∑ i, spinZ c i) (transverse c) := by
  rw [commute_iff_lie_eq]
  simp [transverse,lie_add,lie_product,ladder_Z hc]

theorem transverse_charge (hc : CAR c) : Commute (∑ i, charge c i) (transverse c) := by
  have h (s : Spin) : Commute (∑ i, charge c i) (ladder c s) := by
    rw [commute_iff_lie_eq,ladder,lie_sum]
    simp only [sum_lie,charge_S hc,Finset.sum_const_zero]
  exact ((h up).mul_right (h down)).add_right ((h down).mul_right (h up))

theorem ladder_H (hc : CAR c) (B : Finset (Fin L × Fin L)) (U μ : ℝ) (s : Spin) :
    Commute (hamiltonian c Finset.univ B U μ 0) (ladder c s) := by
  rw [commute_iff_lie_eq]
  apply (smul_eq_zero.mp (show Complex.I • ⁅hamiltonian c Finset.univ B U μ 0,
    ladder c s⁆ = 0 from ?_)).resolve_left Complex.I_ne_zero
  rw [ladder,lie_sum,Finset.smul_sum]
  simp_rw [transverse_continuity hc]
  rw [Finset.sum_comm]
  simp [edgeJ,Finset.sum_sub_distrib]

theorem transverse_H (hc : CAR c) (B : Finset (Fin L × Fin L)) (U μ h : ℝ) :
    Commute (hamiltonian c Finset.univ B U μ h) (transverse c) := by
  have h₁ := ladder_H hc B U μ
  have ht : Commute (hamiltonian c Finset.univ B U μ 0) (transverse c) :=
    ((h₁ up).mul_right (h₁ down)).add_right ((h₁ down).mul_right (h₁ up))
  simp only [hamiltonian,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero] at ht
  exact ht.sub_left ((transverse_Z hc).smul_left _)

end Hubbard.Sector

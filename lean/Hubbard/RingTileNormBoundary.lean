module

public import Hubbard.RingTileNormTile

/-! # Bounds for the open Hamiltonian and the Hermitian endpoint matrices -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingTileNorm
open Fock AuxPhysical AuxSplit AuxTile AuxRebuild AuxEndpoint AuxEnds Finset

variable {L l r : ℕ} (U μ : ℝ)

def hamCost (U μ : ℝ) : ℝ :=
  24 + ‖(U : ℂ)‖ * 24 + ‖2 * (μ : ℂ)‖ * 12

theorem ham_bound (L : ℕ) (h : r-l ≤ 6) :
    ‖ham (L := L) annihilator U μ l r‖ ≤ hamCost U μ := by
  have hb : ‖∑ e ∈ bonds L (range L) l r, bond annihilator e.1 e.2‖ ≤ 24 :=
    (sum_bound (bonds_card L (range L) h) (by norm_num : (0 : ℝ) ≤ 4)
      (fun e _ => Line.norm_bond e.1 e.2)).trans (by norm_num)
  have hv : ‖∑ x ∈ sites L l r, interaction annihilator x‖ ≤ 24 :=
    (sum_bound (sites_card L h) (by norm_num : (0 : ℝ) ≤ 4)
      (fun x _ => Line.norm_interaction x)).trans (by norm_num)
  have hq : ‖∑ x ∈ sites L l r, charge annihilator x‖ ≤ 12 :=
    (sum_bound (sites_card L h) (by norm_num : (0 : ℝ) ≤ 2)
      (fun x _ => Line.norm_density .charge x)).trans (by norm_num)
  simp only [ham, hamiltonian, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  exact sub_bound (add_bound (by rw [norm_neg]; exact hb) (smul_bound (U : ℂ) hv))
    (smul_bound (2 * (μ : ℂ)) hq)

theorem join_bound (L m : ℕ) : ‖AuxInsertion.join (L := L) annihilator m‖ ≤ 4 := by
  unfold AuxInsertion.join
  split
  · rw [norm_neg]; exact Line.norm_bond _ _
  · norm_num

private theorem spinAt_bound (L i : ℕ) :
    Components (spinAt (L := L) annihilator i) 1 := by
  unfold spinAt
  split
  · exact spin_bound _
  · intro a; simp

private theorem currentAt_bound (L i : ℕ) :
    Components (currentAt (L := L) annihilator i) 2 := by
  unfold currentAt
  split
  · exact current_bound _ _
  · intro a; simp

private theorem eps_bound {X Y : Vec (Chain.Space L)}
    (hx : Components X 1) (hy : Components Y 2) : Components (epsComm X Y) 8 := by
  have h (i j : Fin 3) : ‖AuxSplit.comm (X i) (Y j)‖ ≤ 4 :=
    (sub_bound (norm_mul_le_of_le (hx i) (hy j))
      (norm_mul_le_of_le (hy j) (hx i))).trans (by norm_num)
  intro a
  exact (sub_bound (h (nextAxis a) (prevAxis a)) (h (prevAxis a) (nextAxis a))).trans (by norm_num)

theorem Entries.guarded {X : Mat (Chain.Space L)} {b : ℝ}
    (hx : Entries X b) (P : Prop) [Decidable P] : Entries (if P then X else 0) b := by
  split
  · exact hx
  · exact Entries.zero hx.nonneg

theorem endpoint_bound :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ L l r k : ℕ,
      Entries (left (L := L) annihilator U l r k) E ∧
      Entries (right (L := L) annihilator U l r k) E := by
  let a := ‖(U : ℂ)⁻¹‖ * 1
  let b := ‖(U : ℂ)⁻¹‖ * (2 * (1 * 1))
  let d := ‖(2 * Complex.I * (U : ℂ)^2)⁻¹‖ * 8
  let E := max 1 (max a (b+d))
  have hE : 1 ≤ E := le_max_left ..
  refine ⟨E, hE, fun L l r k => ?_⟩
  have hz : Entries (0 : Mat (Chain.Space L)) E := Entries.zero (zero_le_one.trans hE)
  have hs := Entries.aux_bound (spinAt_bound L l)
  have hs₂ : Entries (AuxHermitian.herm (siteTwo (L := L) annihilator U l)) a :=
    (hs.smul _).hermitian
  have hs₃ : Entries (AuxHermitian.herm (siteThree (L := L) annihilator U l)) b := by
    rw [siteThree, sq]
    exact ((hs.mul hs).smul _).hermitian
  have hl : Entries (AuxHermitian.herm (bondLeft (L := L) annihilator U l)) d :=
    ((Entries.aux_bound (eps_bound (spinAt_bound L l) (currentAt_bound L l))).smul _).hermitian
  have hr : Entries (AuxHermitian.herm (bondRight (L := L) annihilator U l)) d :=
    ((Entries.aux_bound (eps_bound (spinAt_bound L (l+1)) (currentAt_bound L l))).smul _).hermitian
  have ha : a ≤ E := le_trans (le_max_left ..) (le_max_right ..)
  have hb : b+d ≤ E := le_trans (le_max_right ..) (le_max_right ..)
  by_cases h : r ≤ L
  · match k with
    | 0 => exact ⟨by rw [left_zero]; exact hz, by rw [right_zero]; exact hz⟩
    | 1 => exact ⟨by rw [left_one]; exact hz, by rw [right_one]; exact hz⟩
    | 2 =>
      simp only [left, right, ite_eq_left h]
      exact ⟨(hs₂.guarded _).mono ha, (hs₂.neg.guarded _).mono ha⟩
    | 3 =>
      simp only [left, right, ite_eq_left h]
      exact ⟨((hs₃.guarded _).add (hl.guarded _)).mono hb,
        ((hs₃.neg.guarded _).add (hr.neg.guarded _)).mono hb⟩
    | _ + 4 => simp only [left, right, ite_eq_left h]; exact ⟨hz, hz⟩
  · simp only [left, right, ite_eq_right h]
    exact ⟨hz, hz⟩

end Hubbard.RingTileNorm

module

public import Hubbard.RingTileNormBasic

/-! # Uniform bounds for the original interval matrix and the Hermitian tiles -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingTileNorm
open Fock AuxPhysical AuxSplit AuxTile AuxRebuild Finset

variable {L l r : ℕ} (U : ℝ)

theorem sites_card (L : ℕ) (h : r-l ≤ 6) : (sites L l r).card ≤ 6 := by
  have he : (sites L l r).card ≤ (Ico l r).card :=
    card_le_card_of_injOn Fin.val
      (fun _ hx => mem_Ico.mpr (mem_filter.mp hx).2) Fin.val_injective.injOn
  exact he.trans (by rwa [Nat.card_Ico])

theorem bonds_card (L : ℕ) (B : Finset ℕ) (h : r-l ≤ 6) : (bonds L B l r).card ≤ 6 := by
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (sites_card L h)
  · intro e he
    simp only [mem_coe, bonds, sites, mem_filter, mem_univ, true_and] at he ⊢
    omega
  · intro e he f hf heq
    simp only [mem_coe, bonds, mem_filter] at he hf
    exact Prod.ext heq (Fin.ext (by omega))

theorem bilinear_bound (x y : Fin L) : Components (bilinear annihilator x y) 1 := by
  have he (s t : Spin) : ‖Yangian.E annihilator x s y t‖ ≤ 1 := by
    rw [Yangian.E]
    have hs := Line.norm_annihilator x s
    rw [← norm_star] at hs
    exact (norm_mul_le_of_le hs (Line.norm_annihilator y t)).trans_eq (one_mul _)
  intro a
  fin_cases a
  · exact (smul_bound (1/2 : ℂ) (add_bound (he .up .down) (he .down .up))).trans (by norm_num)
  · exact (smul_bound (-Complex.I/2) (sub_bound (he .up .down) (he .down .up))).trans (by norm_num)
  · exact (smul_bound (1/2 : ℂ) (sub_bound (he .up .up) (he .down .down))).trans (by norm_num)

theorem spin_bound (x : Fin L) : Components (S annihilator x) 1 := bilinear_bound x x

theorem current_bound (x y : Fin L) : Components (j annihilator x y) 2 := by
  intro a
  exact (smul_bound (-Complex.I)
    (sub_bound (bilinear_bound x y a) (bilinear_bound y x a))).trans (by norm_num)

theorem M_bound (L : ℕ) (h : r-l ≤ 6) : Components (M annihilator (sites L l r)) 6 := by
  intro a
  rw [M, Finset.sum_apply]
  refine (sum_bound (sites_card L h) (show (0:ℝ) ≤ 1 by norm_num)
    (fun x _ => spin_bound x a)).trans ?_
  norm_num

def yCost (U : ℝ) := 72 + 6 * (‖(U : ℂ)⁻¹‖ * 2)

theorem Y_bound (L : ℕ) (B : Finset ℕ) (h : r-l ≤ 6) :
    Components (Y annihilator U (sites L l r) (bonds L B l r)) (yCost U) := by
  intro a
  simp only [Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  apply add_bound (a := 72)
  · refine (sum_bound (sites_card L h) (show (0:ℝ) ≤ 12 by norm_num) ?_).trans (by norm_num)
    intro x _
    refine (sum_bound (sites_card L h) (show (0:ℝ) ≤ 2 by norm_num) ?_).trans (by norm_num)
    intro y _
    split
    · unfold cross
      exact (sub_bound (norm_mul_le_of_le (spin_bound x _) (spin_bound y _))
        (norm_mul_le_of_le (spin_bound x _) (spin_bound y _))).trans (by norm_num)
    · simp
  · refine (sum_bound (bonds_card L B h) (show 0 ≤ ‖(U : ℂ)⁻¹‖ * 2 by positivity)
      (fun e _ => smul_bound _ (current_bound e.1 e.2 a))).trans ?_
    norm_num

section Estimates
variable {P Q : Vec (Chain.Space L)} {b : ℝ}

private theorem Z_bound (hq : Components Q b) : Components (Z Q) (b*b+b*b) := by
  intro a
  rw [Z, norm_smul, norm_inv, Complex.norm_I, inv_one, one_mul]
  exact sub_bound (norm_mul_le_of_le (hq _) (hq _)) (norm_mul_le_of_le (hq _) (hq _))

private theorem V_bound (hp : Components P 6) : Components (V P) 648 := by
  have ht (a b d : Fin 3) : ‖P a * P b * P d‖ ≤ 216 :=
    (norm_mul_le_of_le (norm_mul_le_of_le (hp a) (hp b)) (hp d)).trans (by norm_num)
  intro a
  refine (sum_bound (s := (univ : Finset (Fin 3))) (n := 3) (by simp)
    (show (0:ℝ) ≤ 216 by norm_num) ?_).trans (by norm_num)
  intro b _
  exact (smul_bound (1/3 : ℂ) (add_bound (add_bound (ht a b b) (ht b a b)) (ht b b a))).trans
    (by norm_num)

private theorem dot_bound (hp : Components P 6) : ‖dot P P‖ ≤ 108 := by
  refine (sum_bound (s := (univ : Finset (Fin 3))) (n := 3) (by simp)
    (show (0:ℝ) ≤ 6*6 by norm_num) (fun a _ => norm_mul_le_of_le (hp a) (hp a))).trans ?_
  norm_num

private def tCost (b : ℝ) :=
  max 6 (max (b + 2*(6*6)) ((b*b+b*b + 648 + 108 + (2*(6*b) + 2*(b*6))) + 2*(2*(6*6)*6)))

private theorem T_bound (hp : Components P 6) (hq : Components Q b) (k : ℕ) :
    Entries (T P Q k) (tCost b) := by
  have p := Entries.aux_bound hp
  have q := Entries.aux_bound hq
  have h6 : 6 ≤ tCost b := le_max_left ..
  match k with
  | 0 => exact Entries.one.mono (by linarith)
  | 1 => exact p.mono h6
  | 2 =>
    unfold tCost
    rw [T, expTwo]
    apply Entries.mono _ (le_trans (le_max_left ..) (le_max_right ..))
    exact (q.contract (by norm_num)).add ((p.mul p).contract (by norm_num))
  | 3 =>
    have hz := Entries.aux_bound (Z_bound hq)
    have hv := Entries.aux_bound (V_bound hp)
    have hd := Entries.scalar_bound (dot_bound hp)
    have he : Entries (logThree P Q) (b*b+b*b + 648 + 108) := by
      unfold logThree
      exact ((hz.contract (by norm_num)).sub (hv.contract (by norm_num))).sub
        (hd.contract (by norm_num))
    unfold tCost
    rw [T, expThree]
    apply Entries.mono _ (le_trans (le_max_right ..) (le_max_right ..))
    exact (he.add (((p.mul q).add (q.mul p)).contract (by norm_num))).add
      (((p.mul p).mul p).contract (by norm_num))
  | _ + 4 => exact Entries.zero (by linarith)

end Estimates

private theorem W_bound_aux (n : ℕ) (hn : n ≤ 6) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L l r k : ℕ), r-l ≤ n → k ≤ 3 →
      Entries (W (L := L) annihilator U (range L) l r k) C := by
  let T₀ := tCost (yCost U)
  have ht : 6 ≤ T₀ := le_max_left ..
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun L l r k h _ => ?_⟩
    rw [W_empty _ _ _ (by omega)]
    exact Entries.zero zero_le_one
  | succ n ih =>
    obtain ⟨C, hC, hw⟩ := ih (by omega)
    let D := 7 * (2 * (C*T₀))
    have hD : 0 ≤ D := by
      have : 0 ≤ T₀ := by linarith
      dsimp only [D]
      positivity
    refine ⟨T₀ + (6 : ℕ)*D, by push_cast; linarith, fun L l r k h hk => ?_⟩
    by_cases hl : l < r
    · rw [W_eq _ _ _ hl]
      refine (T_bound (M_bound L (h.trans hn)) (Y_bound U L (range L) (h.trans hn)) k).sub ?_
      refine Entries.sum (n := 6) (by rw [Nat.card_Ioo]; omega) hD fun m hm => ?_
      have := mem_Ioo.mp hm
      exact Entries.convolution (by omega)
        (fun i hi => hw L l m i (by omega) (by omega))
        (fun i _ => T_bound (M_bound L (l := m) (r := r) (by omega))
          (Y_bound U L (range L) (by omega)) i)
    · rw [W_empty _ _ _ (le_of_not_gt hl)]
      exact Entries.zero (by push_cast; linarith)

/-- Uniform over Fock-space sizes, locations and formal degrees. -/
theorem tile_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L l r k : ℕ), r-l ≤ 6 →
      Entries (W' (L := L) annihilator U (range L) l r k) C := by
  obtain ⟨C, hC, hw⟩ := W_bound_aux U 6 le_rfl
  refine ⟨C, hC, fun L l r k h => ?_⟩
  unfold W'
  split
  · next hk => exact (hw L l r k h hk).hermitian
  · exact Entries.zero (zero_le_one.trans hC)

end Hubbard.RingTileNorm

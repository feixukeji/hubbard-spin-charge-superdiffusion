module

public import Hubbard.ManyColon

/-!
# Decay of the Gram kernel for colon products

Each ordered subtraction on the right is the corresponding cumulant
with the entire centred left group as distinguished factor. This identity
is valid for all internal positions, including repeated centres.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open Cumulant Finset
variable {p : Model} {w m d : ℕ} {M : ℝ}

def raw : {m : ℕ} → (Fin m → Block p w M) → ChainAlg
  | 1, Y => (Y 0).op
  | 2, Y => raw₂ p (Y 0).op (Y 1).op
  | 3, Y => raw₃ p (Y 0).op (Y 1).op (Y 2).op
  | _, _ => 0

theorem raw_eq_ordered {A : ChainAlg} (hA : state p A = 0)
    (Y : Fin m → Block p w M) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    state p (A * raw Y) = ordered (state p) A (fun i => (Y i).op) univ := by
  match m with
  | 0 => omega
  | 1 =>
    rw [show (univ : Finset (Fin 1)) = {0} by decide, ordered_one hA]
    rfl
  | 2 =>
    rw [ordered_three hA (fun i => (Y i).centred)]
    simp only [raw,raw₂,mul_sub,mul_smul_comm,map_sub,map_smul,mul_one,hA,smul_zero,sub_zero]
  | 3 =>
    rw [ordered_four hA (fun i => (Y i).centred)]
    simp only [raw,raw₃,mul_sub,mul_add,mul_smul_comm,map_sub,map_smul,mul_one,hA,map_add,
      smul_eq_mul]
    ring
  | _+4 => omega

theorem colon_le_of_raw (Y : Fin m → Block p w M) (A : ChainAlg) {K : ℝ}
    (hm : 1 ≤ m) (hm' : m ≤ 3)
    (h : ∀ σ : Fin m → Fin m, Function.Surjective σ →
      ‖state p (A * raw (Y ∘ σ))‖ ≤ K) : ‖state p (A * colon Y)‖ ≤ K := by
  match m with
  | 0 => omega
  | 1 => exact h id Function.surjective_id
  | 2 =>
    have h₁ := h ![0,1] (by intro i; fin_cases i; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩)
    have h₂ := h ![1,0] (by intro i; fin_cases i; exact ⟨1,rfl⟩; exact ⟨0,rfl⟩)
    simp only [colon_two,colon₂,mul_smul_comm,mul_add,map_smul,map_add,norm_smul,norm_div,
      norm_one,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (norm_add_le_of_le h₁ h₂)
      (show (0:ℝ) ≤ 1/2 by norm_num)).trans_eq (by ring)
  | 3 =>
    have h₁ := h ![0,1,2] (by intro i; fin_cases i; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩)
    have h₂ := h ![0,2,1] (by intro i; fin_cases i; exact ⟨0,rfl⟩; exact ⟨2,rfl⟩; exact ⟨1,rfl⟩)
    have h₃ := h ![1,0,2] (by intro i; fin_cases i; exact ⟨1,rfl⟩; exact ⟨0,rfl⟩; exact ⟨2,rfl⟩)
    have h₄ := h ![1,2,0] (by intro i; fin_cases i; exact ⟨2,rfl⟩; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩)
    have h₅ := h ![2,0,1] (by intro i; fin_cases i; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩; exact ⟨0,rfl⟩)
    have h₆ := h ![2,1,0] (by intro i; fin_cases i; exact ⟨2,rfl⟩; exact ⟨1,rfl⟩; exact ⟨0,rfl⟩)
    simp only [colon_three,colon₃,mul_smul_comm,mul_add,map_smul,map_add,norm_smul,norm_div,
      norm_one,Complex.norm_ofNat]
    have h' := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃) h₄) h₅) h₆
    exact (mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 1/6 by norm_num)).trans_eq (by ring)
  | _+4 => omega

theorem colon_decay (hM : 1 ≤ M) (X Y : Fin m → Block p w M)
    (hm : 1 ≤ m) (hm' : m ≤ 3)
    (hmark : ∃ i, ∀ j, d ≤ ((Y i).c - (X j).c).natAbs) :
    ‖state p (star (colon X) * colon Y)‖ ≤
      (cost 3 * 30 * M^6) * rate p ^ (d/4 - 2*w) := by
  refine colon_le_of_raw Y _ hm hm' fun σ hσ => ?_
  have h₀ : state p (star (colon X)) = 0 := by rw [state_star,colon_centred,star_zero]
  rw [raw_eq_ordered h₀ _ hm hm']
  obtain ⟨i,hi⟩ := hmark
  obtain ⟨i',hi'⟩ := hσ i
  have h := marked_bound (S := univ) (Y := fun j => (Y (σ j)).op)
    (c := fun j => (Y (σ j)).c) (d := d) p (controlled_colon X).adjoint.toAway
    (fun j _ => (Y (σ j)).local_even) ⟨i',mem_univ _,by simpa only [hi'] using hi⟩
    (by simpa using hm')
  rw [card_univ,Fintype.card_fin] at h
  have he : (∏ j, ‖(Y (σ j)).op‖) ≤ M^m := by
    simpa using prod_le_prod₀ (s := univ) (fun j _ => norm_nonneg (Y (σ j)).op)
      (fun j _ => (Y (σ j)).bound)
  have hc : cost m ≤ cost 3 := by
    unfold cost
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hm')
      (by exact_mod_cast Nat.factorial_le hm') (by positivity) (by positivity)
  have hc' := cost_nonneg 3
  have hp := rate_pos p
  have hM' := zero_le_one.trans hM
  refine h.trans ?_
  calc
    _ ≤ cost 3 * ((6*rate p^(d/4-2*w)) * (5*M^3 * M^3)) := by
      have hx := he.trans (pow_le_pow_right₀ hM hm')
      gcongr
    _ = _ := by ring

end Hubbard.Line.Many

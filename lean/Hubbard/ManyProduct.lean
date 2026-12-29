module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row and column sums for products of blocks

The projection of a finite set into each block provides a finite rectangle
containing the image. Nonnegativity allows one to drop all inter-block
constraints on the resulting sum.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Many

theorem sum_prod_inj {ι β : Type*} [Fintype ι] {α : ι → Type*}
    {K : ∀ i, α i → ℝ} {u : ι → ℝ} {s : Finset β} {x : β → ∀ i, α i}
    (h0 : ∀ i a, 0 ≤ K i a)
    (h : ∀ i (t : Finset (α i)), ∑ a ∈ t, K i a ≤ u i)
    (hx : Set.InjOn x s) : (∑ b ∈ s, ∏ i, K i (x b i)) ≤ ∏ i, u i := by
  classical
  let t := fun i => s.image (fun b => x b i)
  have hs : s.image x ⊆ Fintype.piFinset t := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨b,hb,rfl⟩
  calc
    _ = ∑ z ∈ s.image x, ∏ i, K i (z i) := (Finset.sum_image hx).symm
    _ ≤ ∑ z ∈ Fintype.piFinset t, ∏ i, K i (z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun z _ _ => Finset.prod_nonneg fun i _ => h0 _ _)
    _ = ∏ i, ∑ a ∈ t i, K i a := (Finset.prod_univ_sum t K).symm
    _ ≤ ∏ i, u i := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun a _ => h0 _ _) (fun i _ => h i _)

theorem sum_geometric {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (x : ℤ) (s : Finset ℤ) :
    ∑ y ∈ s, ρ ^ (y-x).natAbs ≤ 2 * (1-ρ)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hr.le hr'
  have h₁ : HasSum (fun n : ℕ => ρ ^ (n:ℤ).natAbs) (1-ρ)⁻¹ := by simpa using h
  have h₂ : HasSum (fun n : ℕ => ρ ^ (-(n:ℤ)).natAbs) (1-ρ)⁻¹ := by simpa using h
  have h₃ := HasSum.of_nat_of_neg (f := fun n : ℤ => ρ ^ n.natAbs) h₁ h₂
  have h₄ : HasSum (fun y : ℤ => ρ ^ (y-x).natAbs) ((1-ρ)⁻¹ + (1-ρ)⁻¹ - 1) := by
    rw [← (Equiv.addRight x).hasSum_iff]
    simpa [Function.comp_def] using h₃
  refine (h₄.summable.sum_le_tsum s (fun y _ => pow_nonneg hr.le _)).trans ?_
  rw [h₄.tsum_eq]
  linarith

def specialCost (ρ C : ℝ) := C * (1 + 3 * (2 * (1-ρ)⁻¹)) ^ 3

theorem specialCost_nonneg {ρ C : ℝ} (hr' : ρ < 1) (hC : 0 ≤ C) :
    0 ≤ specialCost ρ C := by
  have h := sub_pos.mpr hr'
  unfold specialCost
  positivity

theorem sum_special {m : ℕ} (x : Fin m → ℤ) {ρ C : ℝ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hC : 0 ≤ C) (hm : m ≤ 3)
    {K : (Fin m → ℤ) → ℝ}
    (h : ∀ y, K y ≤ C * ∏ i : Fin m, ∑ j : Fin m, ρ ^ (y i - x j).natAbs)
    (s : Finset (Fin m → ℤ)) : (∑ a ∈ s, K a) ≤ specialCost ρ C := by
  let w := fun y : ℤ => ∑ j : Fin m, ρ ^ (y-x j).natAbs
  let D := 1 + 3 * (2 * (1-ρ)⁻¹)
  have ha := sub_pos.mpr hr'
  have hb : 0 < 2 * (1-ρ)⁻¹ := by positivity
  have hd : 1 ≤ D := by unfold D; linarith
  have hw (t : Finset ℤ) : ∑ y ∈ t, w y ≤ D := by
    unfold w
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => sum_geometric hr hr' (x j) t)).trans ?_
    rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold D
    have h' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right h' hb.le]
  refine (Finset.sum_le_sum (fun y _ => h y)).trans ?_
  rw [← Finset.mul_sum, specialCost]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hp := sum_prod_inj (α := fun _ : Fin m => ℤ) (s := s)
    (x := fun y i => y i) (K := fun _ => w) (u := fun _ => D)
    (fun _ y => Finset.sum_nonneg fun i _ => pow_nonneg hr.le _)
    (fun _ => hw) (fun _ _ _ _ he => he)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  exact hp.trans (pow_le_pow_right₀ hd hm)

end Hubbard.Line.Many

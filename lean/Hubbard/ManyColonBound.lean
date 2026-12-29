module

public import Hubbard.ManyColonDecay
public import Hubbard.ManyProduct

/-!
# Summable majorant for a single colon group

Choose the marked site farthest from the other configuration, using the
minimum distance to that configuration for each site. Splitting the decay
over at most three labels gives a product of geometric row weights.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open Finset

theorem farthest_nearest {m : ℕ} (hm : 1 ≤ m) (X Y : Fin m → ℤ) :
    ∃ d : ℕ, (∃ i, ∀ j, d ≤ (Y i - X j).natAbs) ∧
      (∀ i, ∃ j, (Y i - X j).natAbs ≤ d) := by
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  choose f _ hf using fun i => exists_min_image univ (fun j => (Y i - X j).natAbs) hu
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (Y j - X (f j)).natAbs) hu
  exact ⟨_,⟨i,fun j => hf i j (mem_univ _)⟩,fun j => ⟨f j,hi j (mem_univ _)⟩⟩

def specialRate (p : Model) := Real.exp (Real.log (rate p) / 12)

theorem specialRate_pos (p : Model) : 0 < specialRate p := Real.exp_pos _

theorem specialRate_lt_one (p : Model) : specialRate p < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (Real.log_neg (rate_pos p) (rate_lt_one p)) (by norm_num))

theorem specialRate_pow (p : Model) : specialRate p ^ 12 = rate p := by
  rw [specialRate, ← Real.exp_nat_mul, show ((12:ℕ):ℝ) * (Real.log (rate p) / 12) =
    Real.log (rate p) by push_cast; ring, Real.exp_log (rate_pos p)]

def colonCost (p : Model) (w : ℕ) (M : ℝ) :=
  (Cumulant.cost 3 * 30 * M^6) / rate p ^ (2*w+1)

theorem colonCost_nonneg (p : Model) (w : ℕ) (M : ℝ) : 0 ≤ colonCost p w M := by
  have := rate_pos p
  have := Cumulant.cost_nonneg 3
  unfold colonCost
  positivity

theorem special_rate_product (p : Model) {m d : ℕ} (hm : m ≤ 3)
    (X Y : Fin m → ℤ) (hd : ∀ i, ∃ j, (Y i-X j).natAbs ≤ d) (w : ℕ) :
    rate p ^ (d/4 - 2*w) * rate p ^ (2*w+1) ≤
      ∏ i : Fin m, ∑ j : Fin m, specialRate p ^ (Y i - X j).natAbs := by
  have hp := specialRate_pos p
  have ht := (specialRate_lt_one p).le
  have he : d*m ≤ 12 * ((d/4 - 2*w)+(2*w+1)) := by
    have h := Nat.mul_le_mul_left d hm
    omega
  calc
    _ ≤ ∏ _i : Fin m, specialRate p ^ d := by
      rw [← pow_add, ← specialRate_pow p, ← pow_mul, prod_const, card_univ, Fintype.card_fin,
        ← pow_mul]
      exact pow_le_pow_of_le_one hp.le ht he
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => pow_nonneg hp.le _) fun i _ => ?_
      obtain ⟨j,hj⟩ := hd i
      exact (pow_le_pow_of_le_one hp.le ht hj).trans
        (single_le_sum (f := fun j => specialRate p ^ (Y i - X j).natAbs)
          (fun _ _ => pow_nonneg hp.le _) (mem_univ j))

theorem colon_product_bound {p : Model} {m w : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (X Y : Fin m → Block p w M) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    ‖state p (star (colon X) * colon Y)‖ ≤
      colonCost p w M * ∏ i : Fin m, ∑ j : Fin m, specialRate p ^ ((Y i).c - (X j).c).natAbs := by
  obtain ⟨d,hd,hd'⟩ := farthest_nearest hm (fun i => (X i).c) (fun i => (Y i).c)
  refine (colon_decay hM X Y hm hm' hd).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (special_rate_product p hm' _ _ hd' w) (colonCost_nonneg p w M))
  have hp := rate_pos p
  unfold colonCost
  exact le_of_eq (by field_simp)

theorem special_bound (p : Model) (w : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ K ∧
      ∀ {m : ℕ} (X Y : Fin m → Block p w M), 1 ≤ m → m ≤ 3 →
        ‖state p (star (colon X) * colon Y)‖ ≤
          K * ∏ i : Fin m, ∑ j : Fin m, ρ ^ ((Y i).c - (X j).c).natAbs :=
  ⟨specialRate p,colonCost p w M,specialRate_pos p,specialRate_lt_one p,colonCost_nonneg ..,
    fun X Y => colon_product_bound hM X Y⟩

variable {p : Model} {m w : ℕ} {M : ℝ}

theorem colon_rows (hM : 1 ≤ M) (X : Fin m → Block p w M)
    (Y : (Fin m → ℤ) → Fin m → Block p w M)
    (hy : ∀ y i, (Y y i).c = y i) (hm : 1 ≤ m) (hm' : m ≤ 3) (s : Finset (Fin m → ℤ)) :
    ∑ y ∈ s, ‖state p (star (colon X) * colon (Y y))‖ ≤
      specialCost (specialRate p) (colonCost p w M) := by
  refine sum_special (fun i => (X i).c) (specialRate_pos p) (specialRate_lt_one p)
    (colonCost_nonneg p w M) hm' (fun y => ?_) s
  simpa only [hy] using colon_product_bound hM X (Y y) hm hm'

theorem colon_columns (hM : 1 ≤ M) (X : Fin m → Block p w M)
    (Y : (Fin m → ℤ) → Fin m → Block p w M)
    (hy : ∀ y i, (Y y i).c = y i) (hm : 1 ≤ m) (hm' : m ≤ 3) (s : Finset (Fin m → ℤ)) :
    ∑ y ∈ s, ‖state p (star (colon (Y y)) * colon X)‖ ≤
      specialCost (specialRate p) (colonCost p w M) := by
  refine (le_of_eq ?_).trans (colon_rows hM X Y hy hm hm' s)
  refine sum_congr rfl fun y _ => ?_
  rw [← norm_star (state p _), ← state_star, star_mul, star_star]

end Hubbard.Line.Many

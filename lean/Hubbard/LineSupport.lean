module

public import Hubbard.BoxTerms
public import Hubbard.LineCore
public import Hubbard.ExpCut

/-!
# Locality and factorisation inside each open box

Each term uses only its anchor and its right neighbour. Deleting the term
at k separates the sites ≤ k from the sites > k. This also deletes the
on-site term at k, which causes no error in a cut comparison as we use
exactly the same deletion in both copies.
-/

@[expose] public section
noncomputable section
open NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard.Line
open Fock CARTrace ExpLocality

variable (p : Model) {n : ℕ} {S : Finset ℤ} {T : Set ℤ} {X : Mat n}

theorem H_full (n : ℕ) : H p n (box n) = Chain.H (2*n+1) p.U p.μ p.h :=
  sum_term _ _ _ _

theorem H_self (n : ℕ) (S : Finset ℤ) : star (H p n S) = H p n S := by
  simp only [H, star_sum, term_self]

theorem H_mem (hs : ∀ i ∈ S, i ∈ T ∧ i+1 ∈ T) :
    H p n S ∈ supp n T := by
  apply sum_mem
  exact fun i hi => term_mem _ _ _ (hs i hi).1 (hs i hi).2

theorem H_comm (hs : ∀ i ∈ S, i ∉ T ∧ i+1 ∉ T) (hx : X ∈ supp n T) :
    Commute (H p n S) X := by
  apply Commute.sum_left
  exact fun i hi => term_comm _ _ _ (hs i hi).1 (hs i hi).2 hx

theorem term_far (n : ℕ) (i j : ℤ) (hij : 1 < |i - j|) :
    Commute (term n p.U p.μ p.h i) (term n p.U p.μ p.h j) :=
  term_pair_comm n p.U p.μ p.h hij

/-- The unnormalised Gibbs weight of an arbitrary collection of terms. -/
def W (n : ℕ) (S : Finset ℤ) : Mat n := Thermal.boltzmann p.β (H p n S)

theorem W_pos (n : ℕ) (S : Finset ℤ) : (W p n S).PosDef :=
  Thermal.boltzmann_posDef (H_self p n S) _

theorem W_mem (hs : ∀ i ∈ S, i ∈ T ∧ i+1 ∈ T) : W p n S ∈ supp n T :=
  supp_exp ((supp n T).smul_mem (H_mem p hs) _)

theorem W_comm (hs : ∀ i ∈ S, i ∉ T ∧ i+1 ∉ T) (hx : X ∈ supp n T) :
    Commute (W p n S) X :=
  ((H_comm p hs hx).smul_left _).exp_left

theorem norm_expect_le (n : ℕ) (S : Finset ℤ) (X : Mat n) :
    ‖expect p n S X‖ ≤ ‖X‖ :=
  norm_trace_div_le (W_pos p n S) X

theorem expect_sub (n : ℕ) (S : Finset ℤ) (X Y : Mat n) :
    expect p n S (X-Y) = expect p n S X - expect p n S Y := by
  simp only [expect, Thermal.gibbs, mul_sub, Matrix.trace_sub, sub_div]

theorem norm_expect_sub_le (n : ℕ) (S : Finset ℤ) (X Y : Mat n) :
    ‖expect p n S X - expect p n S Y‖ ≤ ‖X-Y‖ := by
  rw [← expect_sub]
  exact norm_expect_le p n S _

theorem expect_one (n : ℕ) (S : Finset ℤ) : expect p n S 1 = 1 := by
  change (W p n S * 1).trace / (W p n S).trace = _
  rw [mul_one, div_self (W_pos p n S).trace_pos.ne']

def before (S : Finset ℤ) (k : ℤ) := S.filter (· < k)
def after (S : Finset ℤ) (k : ℤ) := S.filter (fun i => ¬i < k)

variable {k : ℤ}

lemma before_mem (S : Finset ℤ) (k : ℤ) :
    ∀ i ∈ before S k, i ∈ Set.Iic k ∧ i+1 ∈ Set.Iic k := by
  simp only [before, Finset.mem_filter, Set.mem_Iic]
  intros
  omega

lemma after_mem (hk : k ∉ S) :
    ∀ i ∈ after S k, i ∈ Set.Ioi k ∧ i+1 ∈ Set.Ioi k := by
  intro i hi
  obtain ⟨him, hil⟩ := Finset.mem_filter.mp hi
  have : i ≠ k := fun e => hk (e ▸ him)
  simp only [Set.mem_Ioi]
  omega

lemma before_away (S : Finset ℤ) (k : ℤ) :
    ∀ i ∈ before S k, i ∉ Set.Ioi k ∧ i+1 ∉ Set.Ioi k := by
  simpa only [Set.mem_Ioi, not_lt, Set.mem_Iic] using before_mem S k

lemma after_away (hk : k ∉ S) :
    ∀ i ∈ after S k, i ∉ Set.Iic k ∧ i+1 ∉ Set.Iic k := by
  simpa only [Set.mem_Iic, not_le, Set.mem_Ioi] using after_mem hk

lemma W_split (n : ℕ) (hk : k ∉ S) :
    W p n S = W p n (before S k) * W p n (after S k) := by
  have he : H p n S = H p n (before S k) + H p n (after S k) :=
    (Finset.sum_filter_add_sum_filter_not S (· < k) _).symm
  have hc := H_comm p (before_away S k) (H_mem (n := n) p (after_mem hk))
  rw [W, W, W, Thermal.boltzmann, he, smul_add]
  exact Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)

lemma W_split_rev (n : ℕ) (hk : k ∉ S) :
    W p n S = W p n (after S k) * W p n (before S k) := by
  rw [W_split p n hk, (W_comm p (before_away S k) (W_mem (n := n) p (after_mem hk))).eq]

lemma split_disjoint (n : ℕ) (k : ℤ) :
    Disjoint {i : Fin (2*n+1) | pos i ∈ Set.Iic k} {i | pos i ∈ Set.Ioi k} :=
  Set.disjoint_left.mpr fun i ha hb => (not_lt.mpr (show pos i ≤ k from ha)) hb

theorem factor_at_cut {Y : Mat n} (hk : k ∉ S)
    (hx : X ∈ supp n (Set.Iic k)) (hy : Y ∈ supp n (Set.Ioi k)) :
    (W p n S * (X*Y)).trace * (W p n S).trace =
      (W p n S * X).trace * (W p n S * Y).trace := by
  rw [W_split p n hk]
  exact trace_factor (car_chain _) (split_disjoint n k)
    (W_mem p (before_mem S k)) (W_mem p (after_mem hk)) hx hy
    (W_comm p (after_away hk) hx)

theorem factor_at_cut_rev {Y : Mat n} (hk : k ∉ S)
    (hx : X ∈ supp n (Set.Ioi k)) (hy : Y ∈ supp n (Set.Iic k)) :
    (W p n S * (X*Y)).trace * (W p n S).trace =
      (W p n S * X).trace * (W p n S * Y).trace := by
  rw [W_split_rev p n hk]
  exact trace_factor (car_chain _) (split_disjoint n k).symm
    (W_mem p (after_mem hk)) (W_mem p (before_mem S k)) hx hy
    (W_comm p (before_away S k) hx)

theorem left_at_cut (hk : k ∉ S) (hx : X ∈ supp n (Set.Iic k)) :
    expect p n S X = expect p n (before S k) X := by
  change (W p n S * X).trace / (W p n S).trace = _
  have hne := (W_pos p n S).trace_pos.ne'
  rw [W_split p n hk] at hne ⊢
  exact trace_ratio_left (car_chain _) (split_disjoint n k)
    (W_mem p (before_mem S k)) (W_mem p (after_mem hk)) hx
    (W_comm p (after_away hk) hx) hne

theorem right_at_cut (hk : k ∉ S) (hx : X ∈ supp n (Set.Ioi k)) :
    expect p n S X = expect p n (after S k) X := by
  change (W p n S * X).trace / (W p n S).trace = _
  have hne := (W_pos p n S).trace_pos.ne'
  rw [W_split_rev p n hk] at hne ⊢
  exact trace_ratio_left (car_chain _) (split_disjoint n k).symm
    (W_mem p (after_mem hk)) (W_mem p (before_mem S k)) hx
    (W_comm p (before_away S k) hx) hne

end Hubbard.Line

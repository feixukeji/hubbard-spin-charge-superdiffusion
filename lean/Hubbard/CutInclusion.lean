module

public import Hubbard.LineMixing
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel

/-!
# Inclusion-exclusion for arbitrary finite sets of cuts

Strictly increasing relabelling can only increase the separation in the
one-dimensional locality bound. This lets us thin the cut set arbitrarily
without changing the exponential decay constant. The mixed sum for two
disjoint sets contains exactly the terms meeting both sets.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Finset ℕ → Matrix ι ι ℂ} {M N : ℕ} {C : ℝ}

theorem Estimates.reindex (h : Estimates W M C) {e : ℕ → ℕ} (he : StrictMono e)
    (hM : e N ≤ M) : Estimates (fun S => W (S.image e)) N C := by
  have hlt (c : ℕ) (hc : c < N) : e c < M := (he hc).trans_le hM
  have hsub (S : Finset ℕ) (hS : S ⊆ Finset.range N) : S.image e ⊆ Finset.range M :=
    Finset.image_subset_iff.mpr fun i hi => Finset.mem_range.mpr
      (hlt i (Finset.mem_range.mp (hS hi)))
  constructor
  · exact fun S hS => h.pos _ (hsub S hS)
  · intro S hS c hc
    simpa only [ratio, Finset.image_insert] using h.bound _ (hsub S hS) _ (hlt c hc)
  · intro S hS c hc
    simpa only [Finset.image_insert] using h.rev _ (hsub S hS) _ (hlt c hc)
  · intro S hS c hc n hn
    have hC : 0 ≤ C := (norm_nonneg _).trans (h.bound _ (hsub S hS) _ (hlt c hc))
    have hgap : c-n ≤ e c - e n := by
      have hl := he.add_le_nat (c-n) n
      rw [Nat.sub_add_cancel hn.le] at hl
      omega
    have hp := (h.locality _ (hsub S hS) _ (hlt c hc) _ (he hn)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgap) hC)
    simpa only [ratio, Finset.image_insert] using hp

end Hubbard.Cut

namespace Hubbard.Line

open ExpLocality

/-- Inclusion-exclusion polynomial of a finite set of integer cuts. -/
def cutSum (z : ℂ) (L : Finset ℤ) (F : Finset ℤ → ℂ) : ℂ :=
  ∑ D ∈ L.powerset, z ^ D.card * F D

/-- Enumerate a finite cut set in increasing order, extending it strictly
past its last element. This includes the empty cut set. -/
theorem exists_cutIndex (L : Finset ℤ) :
    ∃ d : ℕ → ℤ, StrictMono d ∧ ∀ j < L.card, d j ∈ L := by
  obtain ⟨b, hb⟩ := L.bddAbove
  let d (j : ℕ) : ℤ := if h : j < L.card then L.orderEmbOfFin rfl ⟨j,h⟩ else b + 1 + j
  refine ⟨d, ?_, fun j hj => ?_⟩
  · intro i j hij
    by_cases hj : j < L.card
    · simp only [d, dite_eq_left hj, dite_eq_left (hij.trans hj)]
      exact (L.orderEmbOfFin rfl).strictMono (show (⟨i, hij.trans hj⟩ : Fin L.card) <
        ⟨j,hj⟩ from hij)
    · by_cases hi : i < L.card
      · have hi' : L.orderEmbOfFin rfl ⟨i,hi⟩ ≤ b := hb (L.orderEmbOfFin_mem rfl _)
        simp only [d, dite_eq_left hi, dite_eq_right hj]
        omega
      · simp only [d, dite_eq_right hi, dite_eq_right hj]
        omega
  · rw [show d j = _ from dite_eq_left hj]
    exact L.orderEmbOfFin_mem rfl _

theorem weight_estimates_image (p : Model) (n : ℕ) (S : Finset ℤ) {d : ℕ → ℤ}
    (hd : StrictMono d) (N : ℕ) :
    Cut.Estimates (fun D => W p n (S \ D.image d)) N (cutBound p) := by
  let e (i : ℕ) := (d i - d 0).toNat
  have he : StrictMono e := by
    intro i j hij
    have h0 := hd.monotone (Nat.zero_le i)
    have h := hd hij
    unfold e
    omega
  have h := (weight_estimates p n S (d 0) (e N)).reindex he (le_rfl : e N ≤ e N)
  have hde : (fun i : ℕ => d 0 + (i : ℤ)) ∘ e = d := by
    funext i
    have h0 := hd.monotone (Nat.zero_le i)
    simp only [Function.comp_apply, e]
    omega
  simpa only [cutSet, Finset.image_image, hde] using h

theorem cutSum_eq_image (z : ℂ) (L : Finset ℤ) (F : Finset ℤ → ℂ) {d : ℕ → ℤ}
    (hd : StrictMono d) (hmem : ∀ j < L.card, d j ∈ L) :
    cutSum z L F = ∑ D ∈ (Finset.range L.card).powerset, z ^ D.card * F (D.image d) := by
  have him : (Finset.range L.card).image d = L := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun i hi => hmem i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injective _ hd.injective, Finset.card_range]
  have he : L.powerset = (Finset.range L.card).powerset.image (Finset.image d) :=
    (congrArg Finset.powerset him.symm).trans Finset.powerset_image
  rw [cutSum, he, Finset.sum_image (Finset.image_injective hd.injective).injOn]
  simp only [Finset.card_image_of_injective _ hd.injective]

/-- The mixed part of the polynomial is supported on subsets meeting both
sides of the disjoint union. -/
theorem cutSum_union_sub (z : ℂ) {L R : Finset ℤ} (h : Disjoint L R)
    (F : Finset ℤ → ℂ) :
    cutSum z (L∪R) F - cutSum z L F - cutSum z R F + F ∅ =
      ∑ D ∈ (L∪R).powerset \ (L.powerset ∪ R.powerset), z ^ D.card * F D := by
  have hi : L.powerset ∩ R.powerset = {∅} := by
    ext D
    rw [Finset.mem_inter, Finset.mem_powerset, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hL,hR⟩
      have := Finset.subset_inter hL hR
      rwa [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.subset_empty] at this
    · rintro rfl
      simp
  have hs : L.powerset ∪ R.powerset ⊆ (L∪R).powerset :=
    Finset.union_subset (Finset.powerset_mono.mpr Finset.subset_union_left)
      (Finset.powerset_mono.mpr Finset.subset_union_right)
  have he := Finset.sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset)
    (f := fun D => z ^ D.card * F D)
  rw [hi, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul] at he
  unfold cutSum
  rw [← Finset.sum_sdiff hs, ← sub_add_eq_sub_sub, ← he]
  abel

theorem tendsto_cutSum_union (z : ℂ) {L R : Finset ℤ} (h : Disjoint L R)
    (F : ℕ → Finset ℤ → ℂ) (ht : ∀ D ⊆ L∪R, (D ∩ L).Nonempty → (D ∩ R).Nonempty →
      Tendsto (fun n => F n D) atTop (𝓝 0)) :
    Tendsto (fun n => cutSum z (L∪R) (F n) - cutSum z L (F n) - cutSum z R (F n) + F n ∅)
      atTop (𝓝 0) := by
  simp only [cutSum_union_sub z h]
  let U := (L∪R).powerset \ (L.powerset ∪ R.powerset)
  have hm (D : Finset ℤ) (hD : D ∈ U) : Tendsto (fun n => z ^ D.card * F n D) atTop (𝓝 0) := by
    simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_powerset, not_or] at hD
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hD.2.2
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hD.2.1
    have hL : (D ∩ L).Nonempty := ⟨i, Finset.mem_inter.mpr
      ⟨hi, (Finset.mem_union.mp (hD.1 hi)).resolve_right hi'⟩⟩
    have hR : (D ∩ R).Nonempty := ⟨j, Finset.mem_inter.mpr
      ⟨hj, (Finset.mem_union.mp (hD.1 hj)).resolve_left hj'⟩⟩
    simpa only [mul_zero] using (ht D hD.1 hL hR).const_mul (z ^ D.card)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (f := fun D n => z ^ D.card * F n D) (a := fun _ => 0) U hm

end Hubbard.Line

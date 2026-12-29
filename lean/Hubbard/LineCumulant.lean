module

public import Hubbard.CumulantOrdered
public import Hubbard.LineLocalClustering

/-!
# Arbitrary-order cumulant clustering on the infinite chain

The leftmost label in the product is distinguished but may lie on either
side of the spatial cut. The elementary gap estimate counts the positions
forbidden to a separating cut. Repeated positions reduce that count.
-/

@[expose] public section
noncomputable section

open Finset
namespace Hubbard.Cumulant

/-- An interval containing at most l centres has an empty gap of width
at least the integer part of its span divided by l. -/
theorem exists_gap (D : Finset ℤ) {u v : ℤ} {l g : ℕ}
    (hl : 0 < l) (hg : 0 < g) (hd : D.card ≤ l) (hs : l*g ≤ (v-u).toNat) :
    ∃ k : ℤ, u ≤ k ∧ k < v ∧ ∀ x ∈ D, x ≤ k ∨ k+g ≤ x := by
  let bad (x : ℤ) := Ico (x-g+1) x
  have hc : (D.biUnion bad).card ≤ D.card * (g-1) := by
    refine card_biUnion_le_card_mul _ _ _ fun x _ => ?_
    unfold bad
    rw [Int.card_Ico]
    omega
  have hlt : (D.biUnion bad).card < (Ico u v).card := by
    rw [Int.card_Ico]
    exact lt_of_lt_of_le (lt_of_le_of_lt (hc.trans (Nat.mul_le_mul_right _ hd))
      (Nat.mul_lt_mul_of_pos_left (show g-1 < g by omega) hl)) hs
  obtain ⟨k,hk,hk'⟩ := Finset.not_subset.mp (fun h => hlt.not_ge (card_le_card h))
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  refine ⟨k,h₁,h₂,fun x hx => ?_⟩
  have hn : k ∉ bad x := fun h => hk' (mem_biUnion.mpr ⟨x,hx,h⟩)
  unfold bad at hn
  rw [mem_Ico] at hn
  omega

end Hubbard.Cumulant

namespace Hubbard.Line
open CARTrace Cumulant

variable {ι : Type*} [LinearOrder ι] {a : ChainAlg} {X : ι → ChainAlg} {S P : Finset ι}
  {U V : Set ℤ} {k : ℤ} {N : ℕ} (p : Model)

/-- Only cross-side factors are required to commute. Odd observables
within either block are allowed. -/
theorem ordered_separated
    (hgap : (U ⊆ Set.Iic k ∧ V ⊆ Set.Ioi (k+N-1)) ∨
            (U ⊆ Set.Ioi (k+N-1) ∧ V ⊆ Set.Iic k))
    (ha : a ∈ alg annihilate U) (hP : ¬ S ⊆ P)
    (hx : ∀ i ∈ S ∩ P, X i ∈ alg annihilate U)
    (hy : ∀ i ∈ S \ P, X i ∈ alg annihilate V)
    (hc : ∀ i ∈ S ∩ P, ∀ j ∈ S \ P, Commute (X i) (X j)) :
    ‖ordered (state p) a X S‖ ≤
      cost S.card * ((2 * rate p ^ N) * (‖a‖ * ∏ i ∈ S, ‖X i‖)) := by
  have hp := rate_pos p
  refine ordered_split (state_one p) (norm_state_apply_le p) (by positivity) ?_
    ha hP hx hy hc
  exact fun x h y h' => (chainCov_cluster p h h' hgap).trans (le_of_eq (by ring))

variable {R : ℕ} {x : ℤ} {c : ι → ℤ}

def around (x : ℤ) (R : ℕ) := Set.Icc (x-R) (x+R)

/-- Reordering is limited to pairs whose support intervals are disjoint. -/
def CommutesAway (X : ι → ChainAlg) (c : ι → ℤ) (S : Finset ι) (R : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, 2*R < (c i - c j).natAbs → Commute (X i) (X j)

theorem ordered_across_gap (ha : a ∈ alg annihilate (around x R))
    (hx : ∀ i ∈ S, X i ∈ alg annihilate (around (c i) R))
    (hc : CommutesAway X c S R) (hN : 0 < N) (hP : ¬ S ⊆ P)
    (h : (x ≤ k ∧ (∀ i ∈ S ∩ P, c i ≤ k) ∧ (∀ i ∈ S \ P, k+2*R+N ≤ c i)) ∨
      (k+2*R+N ≤ x ∧ (∀ i ∈ S ∩ P, k+2*R+N ≤ c i) ∧ (∀ i ∈ S \ P, c i ≤ k))) :
    ‖ordered (state p) a X S‖ ≤
      cost S.card * ((2 * rate p ^ N) * (‖a‖ * ∏ i ∈ S, ‖X i‖)) := by
  have hl {y : ℤ} (hy : y ≤ k) : around y R ⊆ Set.Iic (k+R) := by
    intro z hz
    simp only [around, Set.mem_Icc, Set.mem_Iic] at hz ⊢
    omega
  have hr {y : ℤ} (hy : k+2*R+N ≤ y) : around y R ⊆ Set.Ioi (k+R+N-1) := by
    intro z hz
    simp only [around, Set.mem_Icc, Set.mem_Ioi] at hz ⊢
    omega
  have hcomm (i) (hi : i ∈ S ∩ P) (j) (hj : j ∈ S \ P) : Commute (X i) (X j) := by
    refine hc i (mem_inter.mp hi).1 j (mem_sdiff.mp hj).1 ?_
    rcases h with ⟨_,h₁,h₂⟩|⟨_,h₁,h₂⟩ <;> have := h₁ i hi <;> have := h₂ j hj <;> omega
  rcases h with ⟨hx',h₁,h₂⟩|⟨hx',h₁,h₂⟩
  · exact ordered_separated p (k := k+R) (Or.inl ⟨Set.Subset.rfl,Set.Subset.rfl⟩)
      (alg_mono (hl hx') ha) hP
      (fun i hi => alg_mono (hl (h₁ i hi)) (hx i (mem_inter.mp hi).1))
      (fun j hj => alg_mono (hr (h₂ j hj)) (hx j (mem_sdiff.mp hj).1)) hcomm
  · exact ordered_separated p (k := k+R) (Or.inr ⟨Set.Subset.rfl,Set.Subset.rfl⟩)
      (alg_mono (hr hx') ha) hP
      (fun i hi => alg_mono (hr (h₁ i hi)) (hx i (mem_inter.mp hi).1))
      (fun j hj => alg_mono (hl (h₂ j hj)) (hx j (mem_sdiff.mp hj).1)) hcomm

/-- Full quantitative form. Choosing u and v to be the extreme centres
gives the diameter. The diameter loss 2R is independent of the order. -/
theorem ordered_diameter (ha : a ∈ alg annihilate (around x R))
    (hx : ∀ i ∈ S, X i ∈ alg annihilate (around (c i) R))
    (hc : CommutesAway X c S R) {u v : ℤ}
    (hu : u ∈ insert x (S.image c)) (hv : v ∈ insert x (S.image c)) :
    ‖ordered (state p) a X S‖ ≤
      cost S.card * ((2 * rate p ^ ((v-u).toNat / (S.card+1) - 2*R)) *
        (‖a‖ * ∏ i ∈ S, ‖X i‖)) := by
  let g := (v-u).toNat / (S.card+1)
  let d := g - 2*R
  have hd : (v-u).toNat / (S.card+1) - 2*R = d := rfl
  rw [hd]
  by_cases h : d = 0
  · rw [h, pow_zero, mul_one]
    refine (norm_ordered (norm_state_apply_le p) a X S).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num))
      (cost_nonneg _)
  have hg : 0 < g := by unfold d at h; omega
  obtain ⟨j,h₁,h₂,hj⟩ := exists_gap (insert x (S.image c)) (l := S.card+1)
    (by omega) hg ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
    (Nat.mul_div_le _ _)
  have hs (i : ι) (hi : i ∈ S) : c i ≤ j ∨ j+2*R+d ≤ c i := by
    have h' := hj (c i) (mem_insert_of_mem (mem_image_of_mem c hi))
    unfold d at *
    omega
  have hjx := hj x (mem_insert_self ..)
  rcases hjx with hjx|hjx
  · let P := S.filter (fun i => c i ≤ j)
    have hp : ¬ S ⊆ P := by
      intro hsub
      rcases mem_insert.mp hv with he|he
      · omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have := (mem_filter.mp (hsub hi)).2
      omega
    refine ordered_across_gap p ha hx hc (by omega : 0 < d) hp (Or.inl ⟨hjx,?_,?_⟩)
    · exact fun i hi => (mem_filter.mp (mem_inter.mp hi).2).2
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      exact (hs i hi).resolve_left fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
  · let P := S.filter (fun i => j+2*R+d ≤ c i)
    have hjx' : j+2*R+d ≤ x := by unfold d at *; omega
    have hp : ¬ S ⊆ P := by
      intro hsub
      rcases mem_insert.mp hu with he|he
      · omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have := (mem_filter.mp (hsub hi)).2
      omega
    refine ordered_across_gap p ha hx hc (by omega : 0 < d) hp (Or.inr ⟨hjx',?_,?_⟩)
    · exact fun i hi => (mem_filter.mp (mem_inter.mp hi).2).2
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      exact (hs i hi).resolve_right fun h => hi' (mem_filter.mpr ⟨hi,h⟩)

end Hubbard.Line
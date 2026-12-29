module

public import Hubbard.AuxTileCut
public import Hubbard.AuxTileDegree

/-!
# Short support of the physical interval tiles

The degree in retained bond labels is bounded by `k - 1` (natural
subtraction) for `k ≤ 3`. The bound passes to the interval inverse.
Together with `W_missing` this gives `W_short` on every interval `[l,r)`.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxTile
open AuxSplit AuxPhysical

namespace DegreeLE

theorem smul {V : Type*} [AddCommMonoid V] [Module ℂ V] {d : ℕ} {f : Finset ℕ → V}
    (r : ℂ) (hf : DegreeLE d f) : DegreeLE d (fun B => r • f B) :=
  hf.map (r • ·) (smul_add r)

theorem mul {R : Type*} [Ring R] {d n : ℕ} {f g : Finset ℕ → R}
    (hf : DegreeLE d f) (hg : DegreeLE n g) : DegreeLE (d+n) (fun B => f B * g B) :=
  bilinear (· * ·) add_mul mul_add hf hg

end DegreeLE

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem degree_Z {f : Finset ℕ → Vec A} (hf : DegreeLE 1 f) :
    DegreeLE 2 (fun B => Z (f B)) := by
  let F : Vec A → Vec A → Vec A := fun X W a =>
    Complex.I⁻¹ • AuxSplit.comm (X (nextAxis a)) (W (prevAxis a))
  refine DegreeLE.bilinear F ?_ ?_ hf hf
  · intro X V W
    funext a
    simp only [F, AuxSplit.comm, Pi.add_apply, add_mul, mul_add]
    module
  · intro X V W
    funext a
    simp only [F, AuxSplit.comm, Pi.add_apply, add_mul, mul_add]
    module

variable [StarRing A] {L : ℕ} (c : Fin L → Spin → A) (U : ℝ)

/-- The vector `Y` is affine in the indicators of the retained bonds. -/
theorem degree_Y (l r : ℕ) :
    DegreeLE 1 (fun B => Y c U (sites L l r) (bonds L B l r)) := by
  unfold Y bonds
  simp_rw [Finset.sum_filter]
  refine DegreeLE.add (.const _) (DegreeLE.sum fun e _ => ?_)
  refine DegreeLE.term (s := {e.1.val}) (by simp) ?_
  intro B C h
  simp only [h e.1.val (Finset.mem_singleton_self _)]

theorem degree_T (l r k : ℕ) (hk : k ≤ 3) :
    DegreeLE (k-1) (fun B => intervalT c U B l r k) := by
  have hy := degree_Y c U l r
  have ha := hy.map aux (map_add aux)
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · simp only [intervalT, T]; exact .const _
  · simp only [intervalT, T]; exact .const _
  · simp only [intervalT, T, expTwo]
    exact .add (.smul _ ha) (.const _)
  · have hz := (degree_Z hy).map aux (map_add aux)
    have ha' := ha.mono (show 1 ≤ 2 by decide)
    let P := aux (M c (sites L l r))
    have hleft := ha'.map (P * ·) (mul_add P)
    have hright := ha'.map (· * P) (fun x y => add_mul x y P)
    simp only [intervalT, T, expThree, logThree]
    exact .add (.add (.sub (.sub (.smul _ hz) (.const _)) (.const _))
      (.smul _ (.add hleft hright))) (.const _)

/-- Each first-tile product has degree at most `(j-1) + (k-j-1) ≤ k-1`. -/
theorem degree_W (l r k : ℕ) (hk : k ≤ 3) :
    DegreeLE (k-1) (fun B => W c U B l r k) := by
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases hl : l < r
    · simp_rw [W_eq c U _ hl k, conv]
      refine DegreeLE.sub (degree_T c U l r k hk) (DegreeLE.sum fun m hm =>
        DegreeLE.sum fun j hj => ?_)
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hw := ih m (Finset.mem_Ioo.mp hm).2 j (hjk.trans hk)
      have ht := degree_T c U m r (k-j) (by omega)
      exact (hw.mul ht).mono (by omega)
    · simp_rw [W_empty c U _ (le_of_not_gt hl) k]
      exact .const _

variable {c} (B : Finset ℕ) {l r k : ℕ}

/-- The missing-bond criterion phrased directly with the physical bond set. -/
theorem W_missing_bond (hc : CAR c) {x y : Fin L}
    (hx : x ∈ sites L l r) (hy : y ∈ sites L l r) (hxy : x.val + 1 = y.val)
    (hmiss : (x,y) ∉ bonds L B l r) (hk : k ≤ 3) : W c U B l r k = 0 := by
  have hl := (Finset.mem_filter.mp hx).2.1
  have hr := (Finset.mem_filter.mp hy).2.2
  refine W_missing U hc hl (hxy.trans_lt hr) ?_ k hk
  exact fun hb => hmiss (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hxy, hr, hb⟩)

/-- Short support: for degrees zero and one only singletons can contribute;
at degrees two and three the maximum lengths are two and three. -/
theorem W_short (hc : CAR c) (hk : k ≤ 3) (hlen : max 1 k < r - l) :
    W c U B l r k = 0 := by
  have hs : k-1 < (Finset.Ico l (r-1)).card := by rw [Nat.card_Ico]; omega
  refine (degree_W c U l r k hk).zero_of_missing hs ?_ B
  intro z hz C hC
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hz
  exact W_missing U hc hl (by omega) hC k hk

theorem W_short_card (hc : CAR c) (hk : k ≤ 3) (hlen : max 1 k < (sites L l r).card) :
    W c U B l r k = 0 := by
  have hs : (sites L l r).card ≤ (Finset.Ico l r).card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun _ hx => Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2) Fin.val_injective.injOn
  rw [Nat.card_Ico] at hs
  exact W_short U B hc hk (hlen.trans_le hs)

theorem W_length_gt_three (hc : CAR c) (hk : k ≤ 3) (hlen : 3 < r - l) :
    W c U B l r k = 0 :=
  W_short U B hc hk (by omega)

end Hubbard.AuxTile

module

public import Hubbard.LineOpenChain

/-!
# Endpoint sign by reflection of the spin height

The unlabelled space-time configuration fixes the absolute spatial and
temporal increments of the cumulative spin. On the graph of nonzero
integer heights, adjacent vertices cannot have opposite signs. Negating
one connected component preserves all absolute increments and pairs all
negative endpoint contributions with positive ones of the same weight.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge

variable {V : Type*} (G : V → V → Prop) (o : V) (h : V → ℤ)

def Joined (x : V) : Prop :=
  ∀ P : V → Prop, P o →
    (∀ a b, (G a b ∨ G b a) → h a ≠ 0 → h b ≠ 0 → P a → P b) → P x

theorem joined_self : Joined G o h o := fun _ ho _ => ho

theorem joined_step {x y : V} (e : G x y ∨ G y x) (hx : h x ≠ 0) (hy : h y ≠ 0)
    (hj : Joined G o h x) : Joined G o h y :=
  fun P ho hp => hp x y e hx hy (hj P ho hp)

open Classical in
def reflect (x : V) : ℤ := if Joined G o h x then -h x else h x

theorem abs_reflect (x : V) : |reflect G o h x| = |h x| := by
  unfold reflect
  split <;> simp

theorem reflect_ne_zero (x : V) : reflect G o h x ≠ 0 ↔ h x ≠ 0 := by
  unfold reflect
  split <;> simp

theorem reflect_involutive : reflect G o (reflect G o h) = h := by
  funext x
  have he : Joined G o (reflect G o h) x ↔ Joined G o h x := by
    simp only [Joined, reflect_ne_zero]
  simp only [reflect, he]
  split <;> simp_all

theorem abs_diff_reflect {x y : V} (he : G x y) :
    |reflect G o h x - reflect G o h y| = |h x - h y| := by
  by_cases hx : h x = 0
  · have h0 : reflect G o h x = 0 := by simp [reflect, hx]
    simp [hx, h0, abs_reflect]
  by_cases hy : h y = 0
  · have h0 : reflect G o h y = 0 := by simp [reflect, hy]
    simp [hy, h0, abs_reflect]
  have he' : Joined G o h x ↔ Joined G o h y :=
    ⟨joined_step _ _ _ (.inl he) hx hy, joined_step _ _ _ (.inr he) hy hx⟩
  by_cases h' : Joined G o h x
  · rw [reflect, reflect, ite_eq_left h', ite_eq_left (he'.mp h'), neg_sub_neg, abs_sub_comm]
  · rw [reflect, reflect, ite_eq_right h', ite_eq_right (mt he'.mpr h')]

theorem joined_product (hs : ∀ x y, G x y → |h x - h y| ≤ 1) {x : V}
    (hx : Joined G o h x) : 0 ≤ h o * h x := by
  apply hx (fun y => 0 ≤ h o * h y) (mul_self_nonneg _)
  intro a b e ha hb hp
  have hd : |h a - h b| ≤ 1 := e.elim (hs a b) (fun e' => by
    rw [abs_sub_comm]; exact hs b a e')
  rw [abs_le] at hd
  rcases lt_trichotomy (h o) 0 with ho | ho | ho
  · have hneg : h a ≤ 0 := nonpos_of_mul_nonneg_right hp ho
    exact mul_nonneg_of_nonpos_of_nonpos ho.le (by omega)
  · simp [ho]
  · have hpos : 0 ≤ h a := nonneg_of_mul_nonneg_right hp ho
    exact mul_nonneg ho.le (by omega)

theorem pair_nonneg (hs : ∀ x y, G x y → |h x - h y| ≤ 1) (x : V) :
    0 ≤ h o * h x + reflect G o h o * reflect G o h x := by
  by_cases hx : Joined G o h x
  · simp only [reflect, joined_self, hx, ite_true, neg_mul_neg]
    exact add_nonneg (joined_product G o h hs hx) (joined_product G o h hs hx)
  · simp [reflect, joined_self, hx]

end Hubbard.Edge


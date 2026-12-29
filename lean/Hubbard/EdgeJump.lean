module

public import Hubbard.EdgeHeight

/-!
# An exact criterion for allowed hopping

On a nearest-neighbour bond the change of the cumulative magnetisation
has support on a single prefix. Its sign specifies the hopping species.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge

variable {L : ℕ}

def delta (x y i : Fin L) : ℤ := (if i = x then 1 else 0) - (if i = y then 1 else 0)

def Move (x y : Fin L) (s r : Conf L) (σ : Spin) : Prop :=
  ∀ i τ, occ s i τ - occ r i τ = if τ = σ then delta x y i else 0

def Jump (x y : Fin L) (s r : Conf L) : Prop :=
  (∀ i, mass s i - mass r i = delta x y i) ∧
  ∀ k, |height s k - height r k| = |pref (delta x y) k|

theorem pref_sub (f g : Fin L → ℤ) (k : ℕ) :
    pref (f-g) k = pref f k - pref g k := by
  unfold pref
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; split <;> simp

theorem pref_neg (f : Fin L → ℤ) (k : ℕ) : pref (-f) k = -pref f k := by
  simp [pref, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem pref_delta (x y : Fin L) (k : ℕ) :
    pref (delta x y) k = (if x.val < k then 1 else 0) - (if y.val < k then 1 else 0) := by
  have h (a : Fin L) : pref (fun i => if i = a then 1 else 0) k =
      (if a.val < k then 1 else 0) := by
    unfold pref
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  exact (pref_sub (fun i => if i = x then 1 else 0)
    (fun i => if i = y then 1 else 0) k).trans (by rw [h,h])

theorem pref_delta_le (x y : Fin L) (k : ℕ) : |pref (delta x y) k| ≤ 1 := by
  rw [pref_delta, abs_le]
  split_ifs <;> omega

def Neighbours (x y : Fin L) : Prop := x.val+1 = y.val ∨ y.val+1 = x.val

theorem pref_delta_zero {x y : Fin L} (h : Neighbours x y) {k : ℕ}
    (hk : k ≠ max x.val y.val) : pref (delta x y) k = 0 := by
  unfold Neighbours at h
  rw [pref_delta]
  split_ifs <;> omega

variable {x y : Fin L} {s r : Conf L} {σ : Spin}

theorem move_iff :
    Move x y s r σ ↔
      (∀ i, mass s i - mass r i = delta x y i) ∧
      diff s - diff r = (if σ = .up then delta x y else -delta x y) := by
  constructor
  · intro h
    constructor
    · intro i
      have hu := h i .up
      have hd := h i .down
      cases σ <;> simp only [mass, reduceCtorEq, ↓reduceIte] at * <;> omega
    · funext i
      have hu := h i .up
      have hd := h i .down
      cases σ <;> simp only [Pi.sub_apply, Pi.neg_apply, diff, reduceCtorEq, ↓reduceIte] at * <;>
        omega
  · rintro ⟨hm, hd⟩ i τ
    have ha := hm i
    have hb := congrFun hd i
    cases σ <;> cases τ <;>
      simp only [mass, diff, reduceCtorEq, ↓reduceIte, Pi.neg_apply, Pi.sub_apply] at ha hb ⊢ <;>
      omega

theorem Move.jump (h : Move x y s r σ) : Jump x y s r := by
  obtain ⟨hm,hd⟩ := move_iff.mp h
  refine ⟨hm, fun k => ?_⟩
  rw [height, height, ← pref_sub, hd]
  split <;> simp [pref_neg]

theorem Jump.move (hne : Neighbours x y) (h : Jump x y s r) :
    Move x y s r .up ∨ Move x y s r .down := by
  let m := max x.val y.val
  have he (k : ℕ) : |pref (diff s - diff r) k| = |pref (delta x y) k| := by
    rw [pref_sub]; exact h.2 k
  have hz (k : ℕ) (hk : k ≠ m) : pref (diff s - diff r) k = 0 := by
    have ha := he k
    rwa [pref_delta_zero hne hk, abs_zero, abs_eq_zero] at ha
  rcases abs_eq_abs.mp (he m) with hp | hn
  · left
    refine move_iff.mpr ⟨h.1, ?_⟩
    simp only [ite_true]
    apply pref_inj
    intro k
    by_cases hk : k = m
    · exact hk.symm ▸ hp
    · rw [hz k hk, pref_delta_zero hne hk]
  · right
    refine move_iff.mpr ⟨h.1, ?_⟩
    simp only [reduceCtorEq, ite_false]
    apply pref_inj
    intro k
    rw [pref_neg]
    by_cases hk : k = m
    · exact hk.symm ▸ hn
    · rw [hz k hk, pref_delta_zero hne hk, neg_zero]

theorem move_exclusive (hne : x ≠ y) (hu : Move x y s r .up) (hd : Move x y s r .down) :
    False := by
  have ha := hu x .up
  have hb := hd x .up
  simp [delta, hne] at ha hb
  omega

variable {T : Type*} (R : T → T → Prop) (t₀ : T) (f : T → Conf L)

theorem jump_turn {t u : T} (h : R t u) :
    Jump x y (turn R t₀ f t) (turn R t₀ f u) ↔ Jump x y (f t) (f u) := by
  simp only [Jump, mass_turn, height_turn, turned_time R t₀ f h]

theorem eq_turn {t u : T} (h : R t u) :
    turn R t₀ f t = turn R t₀ f u ↔ f t = f u := by
  have he (s r : Conf L) :
      s = r ↔ mass s = mass r ∧ ∀ k, |height s k - height r k| = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨hm,hh⟩
      exact conf_ext hm (funext fun k => sub_eq_zero.mp (abs_eq_zero.mp (hh k)))
  rw [he, he (f t) (f u)]
  simp only [mass_turn, height_turn, turned_time R t₀ f h]

end Hubbard.Edge


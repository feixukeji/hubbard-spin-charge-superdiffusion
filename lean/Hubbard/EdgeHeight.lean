module

public import Hubbard.EdgeReflection

/-!
# Occupation paths and their reflected spin labels

The height is twice the magnetisation of a spatial prefix. Its increment
encodes the spin at a single site. The transformation is an involution on
all Fock configurations, with no admissibility condition on the paths.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge

abbrev Conf (L : ℕ) := Finset (Fin L × Spin)
variable {L : ℕ}

def occ (s : Conf L) (i : Fin L) (σ : Spin) : ℤ := if (i,σ) ∈ s then 1 else 0

def mass (s : Conf L) (i : Fin L) : ℤ := occ s i .up + occ s i .down

def diff (s : Conf L) (i : Fin L) : ℤ := occ s i .up - occ s i .down

theorem occ_le (s : Conf L) (i : Fin L) (σ : Spin) :
    0 ≤ occ s i σ ∧ occ s i σ ≤ 1 := by unfold occ; split <;> omega

theorem abs_diff_le (s : Conf L) (i : Fin L) : |diff s i| ≤ 1 := by
  have hu := occ_le s i .up
  have hd := occ_le s i .down
  rw [diff, abs_le]
  omega

def pref (f : Fin L → ℤ) (k : ℕ) := ∑ i : Fin L, if i.val < k then f i else 0

@[simp] theorem pref_zero (f : Fin L → ℤ) : pref f 0 = 0 := by simp [pref]

theorem pref_succ (f : Fin L → ℤ) (i : Fin L) :
    pref f (i.val + 1) = pref f i.val + f i := by
  unfold pref
  have hv : f i = ∑ j : Fin L, if j = i then f j else 0 := by simp
  rw [hv]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j; simp
  · have hne : j.val ≠ i.val := mt Fin.ext hj
    simp only [ite_eq_right hj]
    split_ifs <;> omega

theorem pref_large (f : Fin L → ℤ) {k : ℕ} (hk : L ≤ k) :
    pref f k = ∑ i : Fin L, f i :=
  Finset.sum_congr rfl fun i _ => ite_eq_left (i.isLt.trans_le hk)

theorem pref_inj {f g : Fin L → ℤ} (h : ∀ k, pref f k = pref g k) : f = g := by
  funext i
  have hs := h (i.val + 1)
  rw [pref_succ, pref_succ, h] at hs
  exact add_left_cancel hs

def height (s : Conf L) := pref (diff s)

theorem conf_ext {s r : Conf L} (hm : mass s = mass r) (hh : height s = height r) :
    s = r := by
  have hd := pref_inj (f := diff s) (g := diff r) (congrFun hh)
  ext ⟨i,σ⟩
  have hm' := congrFun hm i
  have hd' := congrFun hd i
  unfold mass diff at *
  cases σ <;> simp only [occ] at * <;> split_ifs at * <;> first | omega | simp_all

variable {T : Type*} (R : T → T → Prop) (t₀ : T) (f : T → Conf L)

def graph (x y : T × ℕ) : Prop :=
  (x.1 = y.1 ∧ y.2 = x.2+1) ∨ (R x.1 y.1 ∧ x.2 = y.2)

def surface (x : T × ℕ) : ℤ := height (f x.1) x.2

def turned := reflect (graph R) (t₀,L) (surface f)

theorem turned_space (t : T) (i : ℕ) :
    |turned R t₀ f (t,i+1) - turned R t₀ f (t,i)| =
      |height (f t) (i+1) - height (f t) i| := by
  rw [abs_sub_comm, abs_sub_comm (height _ _)]
  exact abs_diff_reflect (graph R) (t₀,L) (surface f)
    (x := (t,i)) (y := (t,i+1)) (.inl ⟨rfl,rfl⟩)

theorem turned_time {t u : T} (h : R t u) (i : ℕ) :
    |turned R t₀ f (t,i) - turned R t₀ f (u,i)| =
      |height (f t) i - height (f u) i| :=
  abs_diff_reflect (graph R) (t₀,L) (surface f)
    (x := (t,i)) (y := (u,i)) (.inr ⟨h,rfl⟩)

def opposite : Spin → Spin
  | .up => .down
  | .down => .up

def turnDiff (t : T) (i : Fin L) : ℤ :=
  turned R t₀ f (t,i.val+1) - turned R t₀ f (t,i.val)

def turn (t : T) : Conf L := Finset.univ.filter fun m =>
  (m.1, if turnDiff R t₀ f t m.1 = diff (f t) m.1 then m.2 else opposite m.2) ∈ f t

theorem occ_turn (t : T) (i : Fin L) (σ : Spin) :
    occ (turn R t₀ f t) i σ =
      occ (f t) i (if turnDiff R t₀ f t i = diff (f t) i then σ else opposite σ) := by
  simp [occ, turn]

theorem mass_turn (t : T) : mass (turn R t₀ f t) = mass (f t) := by
  funext i
  simp only [mass, occ_turn]
  split <;> simp [opposite, add_comm]

theorem diff_turn (t : T) : diff (turn R t₀ f t) = turnDiff R t₀ f t := by
  funext i
  have he : |turnDiff R t₀ f t i| = |diff (f t) i| := by
    rw [turnDiff, turned_space, height, pref_succ, add_sub_cancel_left]
  rw [diff, occ_turn, occ_turn]
  by_cases h : turnDiff R t₀ f t i = diff (f t) i
  · simp [h, diff]
  · rw [ite_eq_right h, ite_eq_right h, opposite, opposite]
    have hh := (abs_eq_abs.mp he).resolve_left h
    unfold diff at hh
    omega

theorem height_turn (t : T) (k : ℕ) :
    height (turn R t₀ f t) k = turned R t₀ f (t,k) := by
  induction k with
  | zero =>
    have hz : |turned R t₀ f (t,0)| = 0 := by
      rw [turned, abs_reflect]; simp [surface, height]
    rw [height, pref_zero, abs_eq_zero.mp hz]
  | succ k ih =>
    by_cases hk : k < L
    · let i : Fin L := ⟨k,hk⟩
      change height _ (i.val+1) = _
      rw [height, pref_succ, show pref (diff (turn R t₀ f t)) i.val = _ from ih,
        diff_turn, turnDiff]
      dsimp [i]; omega
    · have he := turned_space R t₀ f t k
      simp only [height, pref_large _ (show L ≤ k from by omega),
        pref_large _ (show L ≤ k+1 from by omega)] at ih he ⊢
      rw [sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at he
      exact ih.trans he.symm

theorem surface_turn : surface (turn R t₀ f) = turned R t₀ f := by
  funext x
  exact height_turn R t₀ f x.1 x.2

theorem turn_involutive : turn R t₀ (turn R t₀ f) = f := by
  have hs : surface (turn R t₀ (turn R t₀ f)) = surface f := by
    rw [surface_turn, turned, surface_turn, turned, reflect_involutive]
  funext t
  refine conf_ext (by rw [mass_turn, mass_turn]) ?_
  exact funext fun k => congrFun hs (t,k)

end Hubbard.Edge


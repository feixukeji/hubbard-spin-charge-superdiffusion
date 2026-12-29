module

public import Hubbard.CubicSortWord
import Mathlib.Tactic.FinCases

/-!
# Changing the anchored site to the actual current

For a fixed spatial order this gives a bijection between the two integer
transversals, one with the first new site fixed and one with the current
fixed. The shift of the coefficient is real and the operator shift is the
integer action on the zero-momentum space.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ} {δ : ℝ} {σ : TripleOrder} {F : (InsertSites m → ℝ) → ℝ}

abbrev RelativeSites (m : ℕ) := ℤ × ℤ × OldSites m

def relativeLift (u : RelativeSites m) := packedSites 0 u.1 u.2.1 u.2.2

def currentLift (e : InsertSites m ≃ Option (Fin (m+2))) (v : OldSites (m+2))
    (i : InsertSites m) : ℤ := (e i).elim 0 v

def toCurrent (e : InsertSites m ≃ Option (Fin (m+2))) (u : RelativeSites m) :
    OldSites (m+2) :=
  fun i => relativeLift u (e.symm (some i)) - relativeLift u (e.symm none)

def toRelative (e : InsertSites m ≃ Option (Fin (m+2))) (v : OldSites (m+2)) :
    RelativeSites m :=
  let t := currentLift e v
  (t (.inl 1) - t (.inl 0), t (.inl 2) - t (.inl 0),
    fun i => t (.inr i) - t (.inl 0))

theorem currentLift_toCurrent (e : InsertSites m ≃ Option (Fin (m+2))) (u : RelativeSites m)
    (i : InsertSites m) :
    currentLift e (toCurrent e u) i =
      relativeLift u i - relativeLift u (e.symm none) := by
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j <;> simp [currentLift,toCurrent]

theorem relativeLift_toRelative (e : InsertSites m ≃ Option (Fin (m+2))) (v : OldSites (m+2))
    (i : InsertSites m) :
    relativeLift (toRelative e v) i = currentLift e v i - currentLift e v (.inl 0) := by
  cases i with
  | inl i => fin_cases i <;> simp [relativeLift,toRelative,packedSites]
  | inr i => rfl

def relativeEquiv (e : InsertSites m ≃ Option (Fin (m+2))) :
    RelativeSites m ≃ OldSites (m+2) where
  toFun := toCurrent e
  invFun := toRelative e
  left_inv u := by
    have he (i : InsertSites m) :
        currentLift e (toCurrent e u) i - currentLift e (toCurrent e u) (.inl 0) =
          relativeLift u i := by
      rw [currentLift_toCurrent,currentLift_toCurrent,sub_sub_sub_cancel_right,
        show relativeLift u (.inl 0) = 0 from rfl,sub_zero]
    unfold toRelative
    dsimp only
    simp only [he]
    rfl
  right_inv v := by
    funext i
    rw [toCurrent,relativeLift_toRelative,relativeLift_toRelative,sub_sub_sub_cancel_right]
    simp [currentLift]

theorem relativeEquiv_slice (hi : Stationary F) (e : InsertSites m ≃ Option (Fin (m+2)))
    (u : RelativeSites m) :
    slice (rename e F) (relativeEquiv e u) 0 = relativeCoeff F u.2.2 0 u.1 u.2.1 := by
  have he : row (relativeEquiv e u) 0 ∘ e =
      (fun i => (relativeLift u i:ℝ) + -(relativeLift u (e.symm none):ℝ)) := by
    funext i
    have h₁ : row (relativeEquiv e u) 0 (e i) = (currentLift e (toCurrent e u) i:ℝ) := by
      unfold row currentLift
      cases e i <;> simp [relativeEquiv]
    rw [Function.comp_apply,h₁,currentLift_toCurrent,Int.cast_sub,sub_eq_add_neg]
  rw [slice,rename,he,hi]
  rfl

theorem relativeEquiv_word (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (hf : Ranked (insertedRank g σ) δ F) (hd : 2 ≤ δ)
    (u : RelativeSites m) (hu : relativeCoeff F u.2.2 0 u.1 u.2.1 ≠ 0) :
    relativeWord p A q 0 u.1 u.2.1 u.2.2 =
      currentWord p (A q) (childAxes (childEquiv hg σ q) A) 0
        (relativeEquiv (childEquiv hg σ q) u) := by
  let e := childEquiv hg σ q
  have he : e.symm none = q := e.symm_apply_eq.mpr (childEquiv_current hg σ q).symm
  have hs : shifted (relativeEquiv e u) (relativeLift u q) =
      (fun i => relativeLift u (e.symm (some i))) := by
    funext i
    change relativeLift u (e.symm (some i)) - relativeLift u (e.symm none) +
      relativeLift u q = _
    rw [he,sub_add_cancel]
  rw [relativeWord_sorted p A q hg hf hd hu]
  have ht := currentWord_translate p (A q) (childAxes e A) (relativeLift u q) (relativeEquiv e u)
  rw [hs] at ht
  exact ht

end Hubbard.Line.Cubic

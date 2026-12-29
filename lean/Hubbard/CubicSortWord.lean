module

public import Hubbard.CubicInsertionGeometry
public import Hubbard.CubicPairOrbit
public import Hubbard.CubicLocal
public import Hubbard.CubicReindex
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Sorting the physical product on separated sites

A current occupies the bond starting at the marked coordinate. Every
remaining factor is a normalized spin. At separation at least two their
supports are disjoint, so a permutation can be performed in the CAR algebra
before applying the zero-momentum projection.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {m g : ℕ} {δ : ℝ} {σ : TripleOrder} {F : (InsertSites m → ℝ) → ℝ}

def packedSites (x y z : ℤ) (t : OldSites m) : InsertSites m → ℤ :=
  Sum.elim ![x,y,z] t

def relativeCoeff (F : (InsertSites m → ℝ) → ℝ) (t : OldSites m) : Kernel :=
  fun x y z => (F (fun i => (packedSites x y z t i : ℝ)) : ℂ)

def insertFactor (p : Model) (A : InsertSites m → Axis) (q i : InsertSites m)
    (x : ℤ) : ChainAlg :=
  if i = q then currentAxis (A i) x else oldSpin p (A i) x

def relativeWord (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (x y z : ℤ) (t : OldSites m) :=
  project p (insertFactor p A q (.inl 0) x * insertFactor p A q (.inl 1) y *
    insertFactor p A q (.inl 2) z * spinWord p (A ∘ Sum.inr) (projectSite q) t)

def childAxes (e : InsertSites m ≃ Option (Fin (m+2))) (A : InsertSites m → Axis)
    (i : Fin (m+2)) := A (e.symm (some i))

def originalList (m : ℕ) : List (InsertSites m) :=
  .inl 0 :: .inl 1 :: .inl 2 :: List.ofFn Sum.inr

def sortedList (e : InsertSites m ≃ Option (Fin (m+2))) : List (InsertSites m) :=
  e.symm none :: List.ofFn (fun i => e.symm (some i))

theorem originalList_nodup (m : ℕ) : (originalList m).Nodup := by
  simp [originalList,List.nodup_ofFn,List.mem_ofFn,Function.Injective]

theorem originalList_perm (e : InsertSites m ≃ Option (Fin (m+2))) :
    (originalList m).Perm (sortedList e) := by
  have hs : (sortedList e).Nodup := by
    rw [sortedList,List.nodup_cons,List.nodup_ofFn,List.mem_ofFn]
    simp [Function.Injective]
  refine (List.perm_ext_iff_of_nodup (originalList_nodup m) hs).mpr fun i => ?_
  have hi : i ∈ originalList m := by
    cases i with
    | inl i => fin_cases i <;> simp [originalList]
    | inr i => simp [originalList,List.mem_ofFn]
  have hj : i ∈ sortedList e := by
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [sortedList,List.mem_cons,List.mem_ofFn]
    cases j <;> simp
  exact iff_of_true hi hj

theorem insertFactor_comm (p : Model) (A : InsertSites m → Axis) (q i j : InsertSites m)
    (hij : i ≠ j) {x y : ℤ} (h : x+2 ≤ y ∨ y+2 ≤ x) :
    Commute (insertFactor p A q i x) (insertFactor p A q j y) := by
  rw [insertFactor,insertFactor]
  split_ifs with hi hj hj
  · exact (hij (hi.trans hj.symm)).elim
  · exact (current_spin_comm (by omega) (by omega) _ _).smul_right _
  · exact ((current_spin_comm (by omega) (by omega) _ _).smul_right _).symm
  · exact ((spin_comm (by omega) _ _).smul_left _).smul_right _

theorem Ranked.distance (hf : Ranked (insertedRank g σ) δ F) (hd : 2 ≤ δ)
    {u : InsertSites m → ℤ} (hu : F (fun i => (u i:ℝ)) ≠ 0) {i j : InsertSites m}
    (hij : i ≠ j) : u i + 2 ≤ u j ∨ u j + 2 ≤ u i := by
  have hh := hf _ hu
  rcases (insertedRank_injective g σ).ne hij |>.lt_or_gt with h|h
  · left
    exact_mod_cast (show (u i:ℝ) + 2 ≤ u j by linarith [hh i j h])
  · right
    exact_mod_cast (show (u j:ℝ) + 2 ≤ u i by linarith [hh j i h])

theorem sort_product (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (e : InsertSites m ≃ Option (Fin (m+2))) (hq : e q = none)
    (u : InsertSites m → ℤ)
    (hd : ∀ i j, i ≠ j → u i + 2 ≤ u j ∨ u j + 2 ≤ u i) :
    insertFactor p A q (.inl 0) (u (.inl 0)) * insertFactor p A q (.inl 1) (u (.inl 1)) *
        insertFactor p A q (.inl 2) (u (.inl 2)) *
        spinWord p (A ∘ Sum.inr) (projectSite q) (u ∘ Sum.inr) =
      currentAxis (A q) (u q) *
        spinWord p (childAxes e A) none (fun i => u (e.symm (some i))) := by
  let L := fun i => insertFactor p A q i (u i)
  have hh : ((originalList m).map L).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (originalList_nodup m).imp (fun {i j} hij =>
      insertFactor_comm p A q i j hij (hd i j hij))
  have he := ((originalList_perm e).map L).prod_eq' hh
  have hi (i : Fin m) :
      L (.inr i) = Many.site p (A ∘ Sum.inr) (projectSite q) i (u (.inr i)) := by
    cases q <;> simp [L,insertFactor,Many.site,projectSite,eq_comm]
  have hq' : e.symm none = q := e.symm_apply_eq.mpr hq.symm
  have hj (i : Fin (m+2)) :
      L (e.symm (some i)) =
        Many.site p (childAxes e A) none i (u (e.symm (some i))) := by
    have hn : e.symm (some i) ≠ q := by rw [← hq']; exact e.symm.injective.ne (by simp)
    simp [L,insertFactor,Many.site,hn,childAxes]
  simp only [originalList,sortedList,List.map_cons,List.prod_cons,List.map_ofFn,
    Function.comp_def,hq',hi,hj,show L q = currentAxis (A q) (u q) from
      ite_eq_left rfl] at he
  simpa only [mul_assoc,L,spinWord,Function.comp_def] using he

theorem relativeWord_sorted (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (hf : Ranked (insertedRank g σ) δ F) (hd : 2 ≤ δ)
    {x y z : ℤ} {t : OldSites m} (h : relativeCoeff F t x y z ≠ 0) :
    relativeWord p A q x y z t =
      currentWord p (A q) (childAxes (childEquiv hg σ q) A) (packedSites x y z t q)
        (fun i => packedSites x y z t ((childEquiv hg σ q).symm (some i))) := by
  have hu : F (fun i => (packedSites x y z t i:ℝ)) ≠ 0 :=
    fun he => h (by rw [relativeCoeff,he,Complex.ofReal_zero])
  exact congrArg (project p) (sort_product p A q (childEquiv hg σ q) (childEquiv_current hg σ q)
    (packedSites x y z t) (fun _ _ hij => hf.distance hd hu hij))

end Hubbard.Line.Cubic

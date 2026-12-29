module

public import Hubbard.CubicContractions
public import Hubbard.LineManySpin

/-!
# Indexed derivatives of the old spin word

Each summand has exactly one marked site. Its current is unnormalised,
and the missing spin normalisation multiplies the coefficient.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m : ℕ}

abbrev OldSites (m : ℕ) := Fin m → ℤ

def move (x : OldSites m) (i : Fin m) (d : ℤ) : OldSites m :=
  fun j => if i = j then x j + d else x j

@[simp] theorem move_self (x : OldSites m) (i : Fin m) (d : ℤ) : move x i d i = x i + d := by
  simp [move]

@[simp] theorem move_cancel (x : OldSites m) (i : Fin m) (d : ℤ) :
    move (move x i d) i (-d) = x := by
  funext j
  by_cases h : i = j <;> simp [move,h]

def rest {α : Type*} (x : Fin (m+1) → α) := fun i : Fin m => x i.succ

@[simp] theorem rest_move_zero (x : OldSites (m+1)) (d : ℤ) : rest (move x 0 d) = rest x := by
  funext i
  simp [rest,move,Ne.symm (Fin.succ_ne_zero i)]

@[simp] theorem rest_move_succ (x : OldSites (m+1)) (i : Fin m) (d : ℤ) :
    rest (move x i.succ d) = move (rest x) i d := by
  funext j
  simp [rest,move]

@[simp] theorem move_succ_zero (x : OldSites (m+1)) (i : Fin m) (d : ℤ) :
    move x i.succ d 0 = x 0 := by simp [move]

theorem spinWord_head (p : Model) (a : Fin (m+1) → Axis) (x : OldSites (m+1)) :
    spinWord p a none x = oldSpin p (a 0) (x 0) * spinWord p (rest a) none (rest x) := by
  simp only [spinWord,List.ofFn_succ,List.prod_cons,Many.site,reduceCtorEq,ite_false,rest]

theorem spinWord_first (p : Model) (a : Fin (m+1) → Axis) (x : OldSites (m+1)) :
    spinWord p a (some 0) x = currentAxis (a 0) (x 0) *
      spinWord p (rest a) none (rest x) := by
  have h (i : Fin m) : (0 : Fin (m+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero _)
  simp [spinWord,List.ofFn_succ,Many.site,rest,h]

theorem spinWord_mark (p : Model) (a : Fin (m+1) → Axis) (i : Fin m) (x : OldSites (m+1)) :
    spinWord p a (some i.succ) x = oldSpin p (a 0) (x 0) *
      spinWord p (rest a) (some i) (rest x) := by
  simp [spinWord,List.ofFn_succ,Many.site,rest]

theorem translate_word (p : Model) (a : Fin m → Axis) (q : Option (Fin m)) (x : OldSites m)
    (z : ℤ) : translate z (spinWord p a q x) = spinWord p a q (fun i => x i + z) := by
  simp only [spinWord,map_list_prod,List.map_ofFn,Function.comp_def,translate_site]

def wordDiff (p : Model) (a : Fin m → Axis) (x : OldSites m) :=
  ∑ i : Fin m, oldScale p •
    (spinWord p a (some i) (move x i (-1)) - spinWord p a (some i) x)

theorem wordDiff_succ (p : Model) (a : Fin (m+1) → Axis) (x : OldSites (m+1)) :
    wordDiff p a x =
      (oldScale p • (currentAxis (a 0) (x 0 - 1) - currentAxis (a 0) (x 0))) *
        spinWord p (rest a) none (rest x) +
      oldSpin p (a 0) (x 0) * wordDiff p (rest a) (rest x) := by
  rw [wordDiff,Fin.sum_univ_succ,spinWord_first,spinWord_first,move_self,rest_move_zero,
    smul_mul_assoc,sub_mul,sub_eq_add_neg (x 0),wordDiff,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spinWord_mark,spinWord_mark,rest_move_succ,move_succ_zero,mul_smul_comm,mul_sub]

theorem word_derives (hh : p.h = 0) (a : Fin m → Axis) (x : OldSites m) :
    Derives p (spinWord p a none x) (wordDiff p a x) := by
  induction m with
  | zero => simpa [spinWord,wordDiff] using (Derives.one (p := p))
  | succ m ih =>
    rw [spinWord_head,wordDiff_succ]
    exact ((Derives.spin hh (a 0) (x 0)).smul (oldScale p)).mul (ih _ _)

theorem word_mark_mem (p : Model) (a : Fin m → Axis) (q : Option (Fin m)) (x : OldSites m) :
    spinWord p a q x ∈ CARTrace.alg annihilate Set.univ := by
  unfold spinWord
  apply list_prod_mem
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact CARTrace.alg_mono (Set.subset_univ _) (CARTrace.evenAlg_le (site_mem p a q i _))

end Hubbard.Line.Cubic

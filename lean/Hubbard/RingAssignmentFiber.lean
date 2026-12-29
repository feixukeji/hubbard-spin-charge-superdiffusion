module

public import Hubbard.RingLeadingCurrentOrder

/-!
# Assigning positions to labelled blocks of degree two

For a subword, unused positions are assigned `none`. The label set can
then shrink inside a fixed `Fin p`, and no default label is needed when
`p = 0`. Fixing the fibre of one label leaves precisely the assignments
on the complementary positions with that label removed.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingAssignment
open Finset

variable {k p : ℕ}

def fiber (g : Fin k → Fin p) (b : Fin p) : Finset (Fin k) :=
  univ.filter fun i => g i = b

def good (d : Fin k → ℕ) (p : ℕ) : Finset (Fin k → Fin p) :=
  univ.filter fun g => ∀ b, (∑ i ∈ fiber g b, d i) = 2

@[simp] theorem mem_fiber {g : Fin k → Fin p} {b : Fin p} {i : Fin k} :
    i ∈ fiber g b ↔ g i = b := by simp [fiber]

@[simp] theorem mem_good {g : Fin k → Fin p} {d : Fin k → ℕ} :
    g ∈ good d p ↔ ∀ b, (∑ i ∈ fiber g b, d i) = 2 := by simp [good]

def blocks (d : Fin k → ℕ) (s : Finset (Fin k)) :=
  s.powerset.filter fun t => (∑ i ∈ t, d i) = 2

def part (g : Fin k → Option (Fin p)) (b : Fin p) : Finset (Fin k) :=
  univ.filter fun i => g i = some b

def assignments (d : Fin k → ℕ) (s : Finset (Fin k)) (B : Finset (Fin p)) :
    Finset (Fin k → Option (Fin p)) :=
  univ.filter fun g =>
    (∀ i, g i = none ↔ i ∉ s) ∧
    (∀ i b, g i = some b → b ∈ B) ∧
    (∀ b ∈ B, (∑ i ∈ part g b, d i) = 2)

variable {d : Fin k → ℕ} {s t : Finset (Fin k)} {B : Finset (Fin p)}
  {g : Fin k → Option (Fin p)} {b u : Fin p}

@[simp] theorem mem_blocks : t ∈ blocks d s ↔ t ⊆ s ∧ (∑ i ∈ t, d i) = 2 := by
  rw [blocks,mem_filter,mem_powerset]

@[simp] theorem mem_part {i : Fin k} : i ∈ part g b ↔ g i = some b := by simp [part]

theorem mem_assignments : g ∈ assignments d s B ↔
    (∀ i, g i = none ↔ i ∉ s) ∧
    (∀ i b, g i = some b → b ∈ B) ∧
    (∀ b ∈ B, (∑ i ∈ part g b, d i) = 2) := by
  rw [assignments,mem_filter,iff_true_intro (mem_univ _),true_and]

theorem part_mem (hg : g ∈ assignments d s B) (hb : b ∈ B) : part g b ∈ blocks d s := by
  obtain ⟨h,_,hw⟩ := mem_assignments.mp hg
  refine mem_blocks.mpr ⟨?_,hw b hb⟩
  intro i hi
  by_contra hn
  have := mem_part.mp hi
  rw [(h i).mpr hn] at this
  contradiction

theorem assignments_empty (d : Fin k → ℕ) (p : ℕ) :
    assignments d ∅ (∅ : Finset (Fin p)) = {fun _ => none} := by
  ext g
  rw [mem_assignments,mem_singleton]
  constructor
  · intro h
    exact funext fun i => (h.1 i).mpr (notMem_empty i)
  · rintro rfl
    simp

private def put (t : Finset (Fin k)) (z : Option (Fin p)) (g : Fin k → Option (Fin p))
    (i : Fin k) := if i ∈ t then z else g i

private theorem put_restore {z : Option (Fin p)} (h : ∀ i ∈ t, g i = z)
    (y : Option (Fin p)) : put t z (put t y g) = g := by
  funext i
  by_cases hi : i ∈ t <;> simp [put,hi,fun i hi => h i hi]

private theorem part_put_other {z : Option (Fin p)} (hz : z ≠ some u)
    (h : ∀ i ∈ t, g i ≠ some u) : part (put t z g) u = part g u := by
  ext i
  by_cases hi : i ∈ t
  · simp [put,hi,hz,h i hi]
  · simp [put,hi]

private theorem outside_none (hg : g ∈ assignments d (s \ t) (B.erase b)) :
    ∀ i ∈ t, g i = none := by
  intro i hi
  exact ((mem_assignments.mp hg).1 i).mpr fun hs => (mem_sdiff.mp hs).2 hi

private theorem put_other (hg : g ∈ assignments d (s \ t) (B.erase b)) (hu : u ∈ B.erase b) :
    part (put t (some b) g) u = part g u :=
  part_put_other (fun he => (mem_erase.mp hu).1 (Option.some.inj he).symm)
    (fun i hi => by rw [outside_none hg i hi]; simp)

private theorem part_put (hg : g ∈ assignments d (s \ t) (B.erase b)) :
    part (put t (some b) g) b = t := by
  ext i
  by_cases hi : i ∈ t
  · simp [put,hi]
  · have h : g i ≠ some b :=
      fun he => notMem_erase b B ((mem_assignments.mp hg).2.1 i b he)
    simp [put,hi,h]

private theorem put_mem (ht : t ∈ blocks d s) (hb : b ∈ B)
    (hg : g ∈ assignments d (s \ t) (B.erase b)) :
    put t (some b) g ∈ (assignments d s B).filter (fun f => part f b = t) := by
  obtain ⟨hts,hwt⟩ := mem_blocks.mp ht
  obtain ⟨hdom,hran,hw⟩ := mem_assignments.mp hg
  refine mem_filter.mpr ⟨mem_assignments.mpr ⟨?_,?_,?_⟩,part_put hg⟩
  · intro i
    by_cases hi : i ∈ t
    · simp [put,hi,hts hi]
    · simp [put,hi,hdom]
  · intro i u he
    by_cases hi : i ∈ t
    · rw [put,ite_eq_left hi] at he
      exact Option.some.inj he ▸ hb
    · rw [put,ite_eq_right hi] at he
      exact (mem_erase.mp (hran i u he)).2
  · intro u hu
    by_cases he : u = b
    · subst u
      rw [part_put hg,hwt]
    · have hu' := mem_erase.mpr ⟨he,hu⟩
      rw [put_other hg hu',hw u hu']

private theorem remove_mem (hg : g ∈ assignments d s B) (ht : part g b = t) :
    put t none g ∈ assignments d (s \ t) (B.erase b) := by
  obtain ⟨hdom,hran,hw⟩ := mem_assignments.mp hg
  refine mem_assignments.mpr ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ t <;> simp [put,hi,hdom]
  · intro i u he
    by_cases hi : i ∈ t
    · simp [put,hi] at he
    rw [put,ite_eq_right hi] at he
    refine mem_erase.mpr ⟨?_,hran i u he⟩
    rintro rfl
    exact hi (ht ▸ mem_part.mpr he)
  · intro u hu
    have hn (i) (hi : i ∈ t) : g i ≠ some u := by
      have h : g i = some b := mem_part.mp (ht.symm ▸ hi)
      exact fun he => (mem_erase.mp hu).1 (Option.some.inj (he.symm.trans h))
    rw [part_put_other (by simp) hn,hw u (mem_erase.mp hu).2]

/-- Sum over the remaining labels after fixing a fibre. -/
theorem sum_fix_part (ht : t ∈ blocks d s) (hb : b ∈ B) (F G : Finset (Fin k) → ℂ) :
    (∑ g ∈ assignments d s B with part g b = t,
      G (part g b) * ∏ u ∈ B.erase b, F (part g u)) =
    G t * ∑ g ∈ assignments d (s \ t) (B.erase b), ∏ u ∈ B.erase b, F (part g u) := by
  rw [Finset.mul_sum]
  symm
  refine sum_bij' (fun g _ => put t (some b) g) (fun g _ => put t none g)
    (fun _ hg => put_mem ht hb hg) ?_ ?_ ?_ ?_
  · intro g hg
    exact remove_mem (mem_filter.mp hg).1 (mem_filter.mp hg).2
  · exact fun _ hg => put_restore (outside_none hg) _
  · intro g hg
    have he := (mem_filter.mp hg).2
    exact put_restore (fun i hi => mem_part.mp (he.symm ▸ hi)) _
  · intro g hg
    rw [part_put hg]
    exact congrArg (G t * ·) (prod_congr rfl fun u hu => congrArg F (put_other hg hu).symm)

/-- On the full word every position has a label, so `none` is eliminated. -/
theorem sum_good (d : Fin k → ℕ) (p : ℕ) (F : (Fin p → Finset (Fin k)) → ℂ) :
    (∑ g ∈ good d p, F (fiber g)) =
      ∑ g ∈ assignments d univ (univ : Finset (Fin p)), F (part g) := by
  have he (g : Fin k → Fin p) : part (fun i => some (g i)) = fiber g := by
    funext b
    ext i
    simp
  refine sum_bij (fun g _ i => some (g i)) ?_ ?_ ?_ (fun g _ => congrArg F (he g).symm)
  · intro g hg
    rw [mem_assignments,he]
    exact ⟨by simp,by simp,fun b _ => mem_good.mp hg b⟩
  · intro g _ g' _ h
    exact funext fun i => Option.some.inj (congrFun h i)
  · intro f hf
    have hh (i) : ∃ b, some b = f i := Option.ne_none_iff_exists.mp
      (fun h => (mem_assignments.mp hf).1 i |>.mp h (mem_univ _))
    choose g hg using hh
    have hfg : (fun i => some (g i)) = f := funext hg
    refine ⟨g,mem_good.mpr ?_,hfg⟩
    intro b
    rw [← he,hfg]
    exact (mem_assignments.mp hf).2.2 b (mem_univ _)

end Hubbard.Line.RingAssignment

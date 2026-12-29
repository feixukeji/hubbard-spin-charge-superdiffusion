module

public import Hubbard.RingAnchor
public import Hubbard.RingMixedGeometry

/-!
# From inequalities on tile positions to inequalities on block times

A position is an anchor plus an offset in the centred representatives
of the ring. Good anchors prevent wrapping and separate the occupied
intervals of different blocks. For equal block times, physical order
reduces to positivity of the offset of the second spin.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMixed RingAnchor

variable {n k p : ℕ} [NeZero n]

/-- Labels with the same row belong to a single auxiliary trace. -/
def Fits (row width : Fin k → ℕ) (f : Fin k → Fin (2*n)) : Prop :=
  (∀ i, (f i).val + width i ≤ 2*n) ∧
    ∀ i j, i < j → row i = row j → (f i).val + width i ≤ (f j).val

def Ordered (row : Fin k → ℕ) (g : Fin k → Fin p) : Prop :=
  ∀ i j, i < j → row i = row j → g i ≤ g j

def Repeated (row : Fin k → ℕ) (g : Fin k → Fin p) (b : Fin p) : Prop :=
  ∃ i j, i < j ∧ row i = row j ∧ g i = b ∧ g j = b

def Later (g : Fin k → Fin p) (i : Fin k) : Prop := ∃ j, j < i ∧ g j = g i

open Classical in
def off (g : Fin k → Fin p) (r : Fin p → Fin (2*n)) (i : Fin k) : ℤ :=
  if Later g i then coord (r (g i)) else 0

def positions (g : Fin k → Fin p) (r x : Fin p → Fin (2*n)) (i : Fin k) :=
  x (g i) + (off g r i : Fin (2*n))

def margin (r : Fin (2*n)) := (coord r).natAbs + 6

theorem off_bound (g : Fin k → Fin p) (r : Fin p → Fin (2*n)) (i : Fin k) :
    (off g r i).natAbs + 6 ≤ margin (r (g i)) := by
  unfold off margin
  split <;> simp

theorem no_wrap (x : Fin (2*n)) (a : ℤ) (hl : a.natAbs ≤ x.val)
    (hr : x.val+a.natAbs < 2*n) :
    ((x + (a:Fin (2*n))).val:ℤ) = x.val + a := by
  let j : Fin (2*n) := ⟨((x.val:ℤ)+a).toNat,by omega⟩
  have he : (j.val:ℤ) = x.val+a := by dsimp [j]; omega
  have hh : j = x+(a:Fin (2*n)) := by
    have := congrArg (fun t : ℤ => (t:Fin (2*n))) he
    simpa only [Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self] using this
  rw [← hh,he]

variable {row width : Fin k → ℕ} {g : Fin k → Fin p}
  {σ : Equiv.Perm (Fin p)} {r x : Fin p → Fin (2*n)}

theorem positions_val (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ)) (g : Fin k → Fin p)
    (i : Fin k) :
    ((positions g r (x ∘ σ.symm) i).val:ℤ) = (x (σ.symm (g i))).val + off g r i := by
  have h := (mem_Good _ _ |>.mp hx).2.1 (σ.symm (g i))
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
  have := off_bound g r i
  exact no_wrap (x (σ.symm (g i))) (off g r i) (by omega) (by omega)

theorem positions_end (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ))
    (hw : ∀ i, width i ≤ 6) (g : Fin k → Fin p) (i : Fin k) :
    (positions g r (x ∘ σ.symm) i).val + width i ≤ 2*n := by
  have h := (mem_Good _ _ |>.mp hx).2.1 (σ.symm (g i))
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
  have := off_bound g r i
  have := positions_val hx g i
  have := hw i
  omega

theorem before (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ))
    (hw : ∀ i, width i ≤ 6) {i j : Fin k} (hij : σ.symm (g i) < σ.symm (g j)) :
    (positions g r (x ∘ σ.symm) i).val + width i <
      (positions g r (x ∘ σ.symm) j).val := by
  have h := (mem_Good _ _ |>.mp hx).2.2 _ _ hij
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
  have := off_bound g r i
  have := off_bound g r j
  have := positions_val hx g i
  have := positions_val hx g j
  have := hw i
  omega

omit [NeZero n] in
theorem two_letters {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hg : ∀ b, (∑ i with g i = b, q i) = 2) {i j : Fin k} (hij : i < j) (he : g i = g j) :
    ¬ Later g i ∧ Later g j ∧ q i = 1 ∧ q j = 1 := by
  let s := univ.filter fun u => g u = g i
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : j ∈ s.erase i := mem_erase.mpr ⟨hij.ne',mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
  have hs : ∑ u ∈ s, q u = 2 := hg _
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj] at hs
  have := hq i
  have := hq j
  refine ⟨?_,⟨i,hij,he⟩,by omega,by omega⟩
  rintro ⟨u,hu,hu'⟩
  have hmem : u ∈ (s.erase i).erase j :=
    mem_erase.mpr ⟨(hu.trans hij).ne,mem_erase.mpr ⟨hu.ne,mem_filter.mpr ⟨mem_univ _,hu'⟩⟩⟩
  have hp := sum_pos (s := (s.erase i).erase j) (f := q) (fun l _ => hq l) ⟨u,hmem⟩
  omega

theorem same_block {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hg : ∀ b, (∑ i with g i = b, q i) = 2) (h₁ : ∀ i, q i = 1 → width i = 1)
    (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ))
    {i j : Fin k} (hij : i < j) (he : g i = g j) :
    (positions g r (x ∘ σ.symm) i).val + width i ≤
      (positions g r (x ∘ σ.symm) j).val ↔ 0 < coord (r (g i)) := by
  obtain ⟨hi,hj,hqi,_⟩ := two_letters hq hg hij he
  have ha := positions_val hx g i
  have hb := positions_val hx g j
  rw [off,ite_eq_right hi,he] at ha
  rw [off,ite_eq_left hj] at hb
  rw [h₁ i hqi,he]
  omega

theorem fits_iff {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hg : ∀ b, (∑ i with g i = b, q i) = 2) (h₁ : ∀ i, q i = 1 → width i = 1)
    (hw : ∀ i, width i ≤ 6) (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ)) :
    Fits row width (positions g r (x ∘ σ.symm)) ↔
      Ordered row (σ.symm ∘ g) ∧ ∀ b, Repeated row g b → 0 < coord (r b) := by
  constructor
  · intro h
    constructor
    · intro i j hij hr
      by_contra! he
      have := before (g := g) hx hw (i := j) (j := i) he
      have := h.2 i j hij hr
      omega
    · rintro b ⟨i,j,hij,hr,rfl,he⟩
      exact (same_block hq hg h₁ hx hij he.symm).mp (h.2 i j hij hr)
  · rintro ⟨h,h'⟩
    refine ⟨positions_end hx hw g,fun i j hij hr => ?_⟩
    rcases (h i j hij hr).eq_or_lt with he|he
    · have hg' : g i = g j := σ.symm.injective he
      exact (same_block hq hg h₁ hx hij hg').mpr (h' _ ⟨i,j,hij,hr,rfl,hg'.symm⟩)
    exact (before hx hw he).le

end Hubbard.Line.RingPlace

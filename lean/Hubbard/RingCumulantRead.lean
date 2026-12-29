module

public import Hubbard.RingClustering

/-! # Support of local families on the physical even ring -/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open Fock CARTrace

variable {n r : ℕ} {X : Family} {U : Mat n}

theorem evenRead_mem (hu : U ∈ supp n (box r : Set ℤ)) (hr : r < n) :
    evenRead U ∈ evenSupp n (box r : Set ℤ) := by
  suffices ∃ A : Chain.Space (2*n), EvenMatches A U ∧ A ∈ evenSupp n (box r : Set ℤ) by
    obtain ⟨_,ha,hmem⟩ := this
    rwa [evenRead_eq ha]
  unfold supp alg at hu
  induction hu using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,hi,s,rfl⟩ := h
    have hi' : pos i ∈ box r := hi
    rw [mem_box,pos] at hi'
    let j : Fin (2*n) := ⟨i.val,by omega⟩
    have hj : j ∈ {i | pos (addSite (2*n) i) ∈ box r} := hi
    exact ⟨_,evenMatch_gen j s,CARTrace.gen_mem (c := annihilator) hj s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,Matches.one.smul z,(evenSupp n (box r : Set ℤ)).smul_mem (one_mem _) _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨_,ha,hx⟩ := h
    obtain ⟨_,hb,hy⟩ := h'
    exact ⟨_,ha.add hb,add_mem hx hy⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨_,ha,hx⟩ := h
    obtain ⟨_,hb,hy⟩ := h'
    exact ⟨_,ha.mul hb,mul_mem hx hy⟩
  | star _ _ h =>
    obtain ⟨_,ha,hx⟩ := h
    exact ⟨_,ha.star,star_mem hx⟩

theorem LocalAt.evenRead_mem (hx : LocalAt r X) (hr : r < n) :
    evenRead (X n) ∈ evenSupp n (box r : Set ℤ) :=
  Hubbard.Line.evenRead_mem (hx.mem n hr.le) hr

end Hubbard.Line

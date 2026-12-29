module

public import Hubbard.LineRingWindowShift
public import Hubbard.RingCumulant

/-!
# Even local observables as translates in the radial moment bound

The anchor can be any centered even local matrix. Its finite spatial sum
is taken on the physical periodic CAR algebra.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) {n R : ℕ} [NeZero n] {A : Chain.Space (2*n)} {B : ℝ}
  {x : ℤ}

theorem shift_support {L : ℕ} [NeZero L] {S T : Set (Fin L)}
    {Y : Chain.Space L} (a : Fin L) (h : ∀ i ∈ S, i+a ∈ T)
    (hy : Y ∈ evenAlg annihilator S) : ringShift a Y ∈ evenAlg annihilator T := by
  have hm {X : Chain.Space L} (hx : X ∈ letters annihilator S) :
      ringShift a X ∈ letters annihilator T := by
    obtain ⟨i,hi,s,rfl|rfl⟩ := hx
    · exact ⟨_,h i hi,s,Or.inl (ringShift_annihilator _ _ _)⟩
    · exact ⟨_,h i hi,s,Or.inr (by rw [map_star,ringShift_annihilator])⟩
  unfold evenAlg at hy
  induction hy using StarAlgebra.adjoin_induction with
  | mem _ hz =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    exact StarAlgebra.subset_adjoin ℂ _ ⟨_,hm hu,_,hm hv,map_mul _ _ _⟩
  | algebraMap r => rw [AlgHomClass.commutes]; exact (evenAlg _ _).algebraMap_mem r
  | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul _ _ _ _ hu hv => rw [map_mul]; exact mul_mem hu hv
  | star _ _ hu => rw [map_star]; exact star_mem hu

theorem ringShell_mem (hx : x ∈ offsets n) (i : Fin (2*n))
    (hi : pos (addSite (2*n) i) ∈ box R) :
    i + (x : Fin (2*n)) ∈ ringShell n x R := by
  have h := place_abs hx (y := pos (addSite (2*n) i)) (R := R) (by
    rw [mem_box] at hi
    omega)
  rw [add_comm x,place_add,place_of_pos] at h
  exact h

theorem family (ha : A ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R})
    (hb : ‖A‖ ≤ B) (hc : ringExpect p A = 0) :
    RingFamily p R B A (fun x : ℤ => ringShift (x : Fin (2*n)) A) where
  anchor := evenAlg_le ha
  support := fun _ hx => shift_support _ (fun i hi => ringShell_mem hx i hi) ha
  anchor_bound := hb
  bound := fun x _ => ((ringShift_graph (x : Fin (2*n)) A).norm_eq (car_chain _)
    (RingShift.car _)).symm.le.trans hb
  centered := hc
  translate := expect_pow_succ p (fun _ _ => rfl)

end Hubbard.Line.RingWindow

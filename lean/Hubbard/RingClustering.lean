module

public import Hubbard.RingOpen

/-!
# Uniform clustering through the periodic seam

One observable is near the centre of the folded interval, the other in the
exterior on either or both sides. Its support may include the wrap bond.
The estimates hold even when both observables have odd fermion parity.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace ExpLocality

variable (p : Model) {L n r N : ℕ} {X Y B : Mat n} {S : Finset ℤ} {k : ℤ}

def ringExpect (p : Model) {L : ℕ} (A : Chain.Space L) := Thermal.gibbs p.β (ringH p L) A

def ringCov (p : Model) {L : ℕ} (A C : Chain.Space L) :=
  ringExpect p (A*C) - ringExpect p A * ringExpect p C

def ringNorm (p : Model) {L : ℕ} (A : Chain.Space L) :=
  Real.sqrt (ringExpect p (star A * A)).re

def seamCov (B X Y : Mat n) :=
  let g := Thermal.gibbs p.β (H p n (box n) + B)
  g (X*Y) - g X * g Y

def seamNorm (B X : Mat n) :=
  Real.sqrt (Thermal.gibbs p.β (H p n (box n) + B) (star X * X)).re

theorem folded_factor (hb : IsSeam p B) (hk : k ∉ S) (hx : X ∈ supp n (innerSites k))
    (hy : Y ∈ supp n (innerSites k)ᶜ) :
    (foldedW p B S * (X*Y)).trace * (foldedW p B S).trace =
      (foldedW p B S * X).trace * (foldedW p B S * Y).trace := by
  rw [foldedW_split p hb hk]
  have hd : Disjoint {i : Fin (2*n+1) | pos i ∈ innerSites k}
      {i | pos i ∈ (innerSites k)ᶜ} := Set.disjoint_left.mpr fun _ hi hj => hj hi
  exact trace_factor (car_chain _) hd
    (supp_exp (layers_inner p hb S k)) (supp_exp (layers_outer p hb hk)) hx hy
    (layers_comm p hb hk hx).exp_left

theorem folded_factor_cuts (hb : IsSeam p B) (hx : X ∈ supp n (box r : Set ℤ))
    (hy : Y ∈ supp n {i : ℤ | r+N ≤ i.natAbs}) (D : Finset ℕ)
    (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
    (foldedW p B (cutSet S r D) * (X*Y)).trace * (foldedW p B (cutSet S r D)).trace =
      (foldedW p B (cutSet S r D) * X).trace * (foldedW p B (cutSet S r D) * Y).trace := by
  obtain ⟨k,hl,hr,hk⟩ := separating_cut r hd hne
  refine folded_factor p hb (hk S) (supp_mono ?_ hx) (supp_mono ?_ hy)
  · intro i hi
    have h := mem_box.mp hi
    change (i.natAbs:ℤ) ≤ k
    omega
  · intro i hi
    change r+N ≤ i.natAbs at hi
    change ¬(i.natAbs:ℤ) ≤ k
    omega

theorem seam_cluster (hn : 0 < n) (hb : IsSeam p B) (hx : X ∈ supp n (box r : Set ℤ))
    (hy : Y ∈ supp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖seamCov p B X Y‖ ≤ seamRate p ^ N * (2 * ‖X‖ * ‖Y‖) := by
  have h := (foldedW_estimates p hb (Finset.Icc (0:ℤ) n) r N).cluster
    (one_le_seamBound p) X Y (folded_factor_cuts p hb hx hy)
  simp only [cutSet_empty, foldedW_full p hn] at h
  exact h

theorem seam_cluster_inner (hn : 0 < n) (hb : IsSeam p B)
    (hx : X ∈ supp n (box r : Set ℤ))
    (hy : Y ∈ supp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖seamCov p B (star X) Y‖ ≤ seamRate p ^ N * (2 * seamNorm p B X * seamNorm p B Y) := by
  have h := (foldedW_estimates p hb (Finset.Icc (0:ℤ) n) r N).cluster_inner
    (one_le_seamBound p) X Y (folded_factor_cuts p hb (star_mem hx) hy)
  simp only [cutSet_empty, foldedW_full p hn] at h
  exact h

theorem ring_cluster_odd (hn : 0 < n) (hx : X ∈ supp n (box r : Set ℤ))
    (hy : Y ∈ supp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖ringCov p X Y‖ ≤ seamRate p ^ N * (2 * ‖X‖ * ‖Y‖) := by
  simp only [ringCov, ringExpect, ringH_odd]
  exact seam_cluster p hn (oddSeam_isSeam p n) hx hy

theorem ring_cluster_odd_inner (hn : 0 < n) (hx : X ∈ supp n (box r : Set ℤ))
    (hy : Y ∈ supp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖ringCov p (star X) Y‖ ≤ seamRate p ^ N * (2 * ringNorm p X * ringNorm p Y) := by
  simp only [ringCov, ringNorm, ringExpect, ringH_odd]
  exact seam_cluster_inner p hn (oddSeam_isSeam p n) hx hy

/-- Integer coordinates on the physical even ring, with no spare endpoint. -/
def evenSupp (n : ℕ) (T : Set ℤ) :=
  alg (annihilator (L := 2*n)) {i | pos (addSite (2*n) i) ∈ T}

variable {A C : Chain.Space (2*n)}

theorem exists_even_extension {T : Set ℤ} (ha : A ∈ evenSupp n T) :
    ∃ X : Mat n, EvenMatches A X ∧ X ∈ supp n T := by
  unfold evenSupp alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    exact ⟨_, evenMatch_gen i s, gen_mem (k := addSite (2*n) i) hi s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Matches.one.smul z, (supp n T).smul_mem (one_mem _) z⟩
  | add _ _ _ _ h h' =>
    obtain ⟨_,ha,ha'⟩ := h
    obtain ⟨_,hb,hb'⟩ := h'
    exact ⟨_,ha.add hb, add_mem ha' hb'⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨_,ha,ha'⟩ := h
    obtain ⟨_,hb,hb'⟩ := h'
    exact ⟨_,ha.mul hb, mul_mem ha' hb'⟩
  | star _ _ h =>
    obtain ⟨_,ha,ha'⟩ := h
    exact ⟨_,ha.star, star_mem ha'⟩

theorem ringCov_even (hn : 0 < n) (ha : EvenMatches A X) (hc : EvenMatches C Y) :
    ringCov p A C = seamCov p (evenSeam p n) X Y := by
  rw [ringCov, ringExpect, ringExpect, ringExpect, ring_gibbs_even p hn (ha.mul hc),
    ring_gibbs_even p hn ha, ring_gibbs_even p hn hc]
  rfl

theorem ringNorm_even (hn : 0 < n) (ha : EvenMatches A X) :
    ringNorm p A = seamNorm p (evenSeam p n) X := by
  rw [ringNorm, ringExpect, ring_gibbs_even p hn (ha.star.mul ha)]
  rfl

theorem ring_cluster_even (hn : 0 < n) (ha : A ∈ evenSupp n (box r : Set ℤ))
    (hc : C ∈ evenSupp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖ringCov p A C‖ ≤ seamRate p ^ N * (2 * ‖A‖ * ‖C‖) := by
  obtain ⟨X,hX,hx⟩ := exists_even_extension ha
  obtain ⟨Y,hY,hy⟩ := exists_even_extension hc
  rw [ringCov_even p hn hX hY, evenMatches_norm_eq hX, evenMatches_norm_eq hY]
  exact seam_cluster p hn (evenSeam_isSeam p hn) hx hy

theorem ring_cluster_even_inner (hn : 0 < n) (ha : A ∈ evenSupp n (box r : Set ℤ))
    (hc : C ∈ evenSupp n {i : ℤ | r+N ≤ i.natAbs}) :
    ‖ringCov p (star A) C‖ ≤ seamRate p ^ N * (2 * ringNorm p A * ringNorm p C) := by
  obtain ⟨X,hX,hx⟩ := exists_even_extension ha
  obtain ⟨Y,hY,hy⟩ := exists_even_extension hc
  rw [ringCov_even p hn hX.star hY, ringNorm_even p hn hX, ringNorm_even p hn hY]
  exact seam_cluster_inner p hn (evenSeam_isSeam p hn) hx hy

end Hubbard.Line
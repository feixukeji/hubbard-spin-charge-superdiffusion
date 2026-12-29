module

public import Hubbard.BoxCore
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.Linarith

/-!
# Local observables in the increasing open boxes

The common expression condition uses the actual centred injection of lattice
sites. In particular the two representations may have different Fock dimensions.
All assertions concern the tail of the sequence, so the values before its local
support fits in the box are immaterial.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

open Fock CARTrace

abbrev Family := (n : ℕ) → Mat n

variable {n m r s : ℕ} {i : ℤ}

theorem box_mono (hn : n ≤ m) : box n ⊆ box m := by
  intro j hj
  rw [mem_box] at hj ⊢
  omega

/-- The integer coordinate is unchanged by the inclusion. -/
def centre (hn : n ≤ m) : Fin (2*n+1) ↪ Fin (2*m+1) where
  toFun k := site m (pos k)
  inj' := fun a b h => pos_injective
    (site_inj (box_mono hn (pos_mem a)) (box_mono hn (pos_mem b)) h)

theorem centre_site (hn : n ≤ m) (hi : i ∈ box n) :
    centre hn (site n i) = site m i := by
  change site m (pos (site n i)) = _
  rw [pos_site hi]

abbrev Same (hn : n ≤ m) (X : Mat n) (Y : Mat m) :=
  Matches annihilator (fun k => annihilator (centre hn k)) Set.univ X Y

theorem same_gen (hn : n ≤ m) (hi : i ∈ box n) (σ : Spin) :
    Same hn (annihilator (site n i) σ) (annihilator (site m i) σ) := by
  rw [← centre_site hn hi]
  exact Matches.gen (Set.mem_univ _) σ

theorem same_hop (hn : n ≤ m) (hi : i ∈ box n) {j : ℤ} (hj : j ∈ box n) (σ : Spin) :
    Same hn (hop annihilator (site n i) (site n j) σ)
      (hop annihilator (site m i) (site m j) σ) :=
  (same_gen hn hi σ).star.mul (same_gen hn hj σ)

theorem same_num (hn : n ≤ m) (hi : i ∈ box n) (σ : Spin) :
    Same hn (num annihilator (site n i) σ) (num annihilator (site m i) σ) :=
  same_hop hn hi hi σ

theorem same_dens (hn : n ≤ m) (hi : i ∈ box n) (q : Channel) :
    Same hn (dens n q i) (dens m q i) := by
  cases q
  · exact ((same_num hn hi .up).sub (same_num hn hi .down)).smul _
  · exact (((same_num hn hi .up).add (same_num hn hi .down)).sub Matches.one).smul _

theorem same_onsite (hn : n ≤ m) (hi : i ∈ box n) (U μ h : ℝ) :
    Same hn (onsite n U μ h i) (onsite m U μ h i) := by
  have p (σ : Spin) := (same_num hn hi σ).sub (Matches.one.smul (1/2))
  exact ((((p .up).mul (p .down)).smul _).sub ((same_dens hn hi .charge).smul _)).sub
    ((same_dens hn hi .spin).smul _)

theorem same_bond (hn : n ≤ m) (hi : i ∈ box n) {j : ℤ} (hj : j ∈ box n) :
    Same hn (bond annihilator (site n i) (site n j))
      (bond annihilator (site m i) (site m j)) :=
  ((same_hop hn hi hj .up).add (same_hop hn hi hj .down)).add
    ((same_hop hn hj hi .up).add (same_hop hn hj hi .down))

theorem same_term (hn : n ≤ m) (hi : i ∈ box n) (hj : i+1 ∈ box n) (U μ h : ℝ) :
    Same hn (term n U μ h i) (term m U μ h i) := by
  rw [term, term, ite_eq_left hi, ite_eq_left hj, ite_eq_left (box_mono hn hi), ite_eq_left (box_mono hn hj)]
  exact (same_onsite hn hi U μ h).sub (same_bond hn hi hj)

/-- A finite expression in the CAR generators, supported on the sites in
`[-r,r]` and represented consistently in every box of radius at least `r`. -/
structure LocalAt (r : ℕ) (X : Family) : Prop where
  mem : ∀ n, r ≤ n → X n ∈ supp n (box r : Set ℤ)
  same : ∀ n, r ≤ n → ∀ m (hn : n ≤ m), Same hn (X n) (X m)

def Local (X : Family) : Prop := ∃ r, LocalAt r X

variable {X Y : Family}

namespace LocalAt

theorem mono (hx : LocalAt r X) (hrs : r ≤ s) : LocalAt s X :=
  ⟨fun n hn => supp_mono (show (box r : Set ℤ) ⊆ (box s : Set ℤ) from
    fun _ hi => box_mono hrs hi) (hx.mem n (hrs.trans hn)),
    fun n hn => hx.same n (hrs.trans hn)⟩

theorem zero (r : ℕ) : LocalAt r 0 :=
  ⟨fun _ _ => zero_mem _, fun _ _ _ _ => Matches.zero⟩

theorem one (r : ℕ) : LocalAt r 1 :=
  ⟨fun _ _ => one_mem _, fun _ _ _ _ => Matches.one⟩

theorem add (hx : LocalAt r X) (hy : LocalAt r Y) : LocalAt r (X+Y) :=
  ⟨fun n hn => add_mem (hx.mem n hn) (hy.mem n hn),
    fun n hn m hm => (hx.same n hn m hm).add (hy.same n hn m hm)⟩

theorem mul (hx : LocalAt r X) (hy : LocalAt r Y) : LocalAt r (X*Y) :=
  ⟨fun n hn => mul_mem (hx.mem n hn) (hy.mem n hn),
    fun n hn m hm => (hx.same n hn m hm).mul (hy.same n hn m hm)⟩

theorem smul (hx : LocalAt r X) (z : ℂ) : LocalAt r (z • X) :=
  ⟨fun n hn => (supp n _).smul_mem (hx.mem n hn) z,
    fun n hn m hm => (hx.same n hn m hm).smul z⟩

theorem adjoint (hx : LocalAt r X) : LocalAt r (star X) :=
  ⟨fun n hn => star_mem (hx.mem n hn), fun n hn m hm => (hx.same n hn m hm).star⟩

theorem exp (hx : LocalAt r X) : LocalAt r (fun n => NormedSpace.exp (X n)) :=
  ⟨fun n hn => supp_exp (hx.mem n hn), fun n hn m hm => (hx.same n hn m hm).exp⟩

end LocalAt

namespace Local

theorem zero : Local 0 := ⟨0, LocalAt.zero _⟩
theorem one : Local 1 := ⟨0, LocalAt.one _⟩
theorem add (hx : Local X) (hy : Local Y) : Local (X + Y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  exact ⟨max r s, (hr.mono (le_max_left ..)).add (hs.mono (le_max_right ..))⟩

theorem mul (hx : Local X) (hy : Local Y) : Local (X * Y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  exact ⟨max r s, (hr.mono (le_max_left ..)).mul (hs.mono (le_max_right ..))⟩

theorem smul (hx : Local X) (z : ℂ) : Local (z • X) :=
  hx.imp fun _ hr => hr.smul z

theorem neg (hx : Local X) : Local (-X) := by simpa using hx.smul (-1)

theorem sub (hx : Local X) (hy : Local Y) : Local (X - Y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem adjoint (hx : Local X) : Local (star X) :=
  hx.imp fun _ hr => hr.adjoint

theorem exp (hx : Local X) : Local (fun n => NormedSpace.exp (X n)) :=
  hx.imp fun _ hr => hr.exp

theorem sum {α : Type*} {S : Finset α} {f : α → Family}
    (hf : ∀ i ∈ S, Local (f i)) : Local (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end Local

/-- Local annihilators on the integer lattice. -/
def destroy (x : ℤ) (σ : Spin) : Family := fun n => annihilator (site n x) σ

theorem mem_box_natAbs (x : ℤ) : x ∈ box x.natAbs := by rw [mem_box]; omega

theorem local_destroy (x : ℤ) (σ : Spin) : Local (destroy x σ) := by
  refine ⟨x.natAbs, ?_, ?_⟩
  · intro k hk
    apply CARTrace.gen_mem
    change pos (site k x) ∈ box x.natAbs
    rw [pos_site (box_mono hk (mem_box_natAbs _))]
    exact mem_box_natAbs x
  · intro k hk l hl
    exact same_gen hl (box_mono hk (mem_box_natAbs _)) σ

theorem local_dens (x : ℤ) (q : Channel) : Local (fun n => dens n q x) := by
  have p (σ : Spin) := (local_destroy x σ).adjoint.mul (local_destroy x σ)
  cases q
  · exact ((p .up).sub (p .down)).smul (1/2)
  · exact (((p .up).add (p .down)).sub Local.one).smul (1/2)

end Hubbard.Line

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# The staggered particle-hole substitution (Section 2.5)

The proof works in any complex star algebra, for any CAR family on the sites.
A colouring encodes the two sublattices, including the wrap bond of an even ring.
No representation of an infinite-volume thermal state is assumed here.
-/

@[expose] public section

noncomputable section
namespace Hubbard

inductive Spin where
  | up | down deriving DecidableEq

open Spin

variable {ι A : Type*} [Ring A] [StarRing A]

def anti (u v : A) : A := u * v + v * u

/-- Canonical anticommutation relations. The two creation operators' relation
follows by taking adjoints. -/
structure CAR (c : ι → Spin → A) : Prop where
  aa : ∀ x s y t, anti (c x s) (c y t) = 0
  diag : ∀ x s, anti (c x s) (star (c x s)) = 1
  off : ∀ x s y t, x ≠ y ∨ s ≠ t → anti (c x s) (star (c y t)) = 0

variable (c : ι → Spin → A) (p : ι → Bool)

/-- `p x = true` gives the minus sign. -/
def shiba (x : ι) : Spin → A
  | up => c x up
  | down => if p x then -star (c x down) else star (c x down)

@[simp] theorem shiba_twice : shiba (shiba c p) p = c := by
  funext x s
  cases s <;> cases hp : p x <;> simp [shiba, hp]

omit [StarRing A] in
private lemma anti_comm (u v : A) : anti u v = anti v u := add_comm _ _

omit [StarRing A] in
private lemma anti_neg_l (u v : A) : anti (-u) v = -anti u v := by
  simp [anti, add_comm]

omit [StarRing A] in
private lemma anti_neg_r (u v : A) : anti u (-v) = -anti u v := by
  simp [anti, add_comm]

variable {c}

lemma CAR.cc (h : CAR c) (x : ι) (s : Spin) (y : ι) (t : Spin) :
    anti (star (c x s)) (star (c y t)) = 0 := by
  simpa [anti] using congrArg star (h.aa y t x s)

theorem CAR.shiba (h : CAR c) : CAR (Hubbard.shiba c p) := by
  constructor
  · intro x s y t
    cases s <;> cases t <;> cases hx : p x <;> cases hy : p y <;>
      simp [Hubbard.shiba, hx, hy, anti_neg_l, anti_neg_r, h.aa, h.cc,
        h.off x up y down (.inr (by decide)),
        show anti (star (c x down)) (c y up) = 0 from
          (anti_comm ..).trans (h.off y up x down (.inr (by decide)))]
  · intro x s
    cases s <;> cases hx : p x <;>
      simp [Hubbard.shiba, hx, anti_neg_l, anti_neg_r, h.diag,
        show anti (star (c x down)) (c x down) = 1 from (anti_comm ..).trans (h.diag ..)]
  · intro x s y t hne
    cases s <;> cases t
    · exact h.off x up y up hne
    · cases hy : p y <;> simp [Hubbard.shiba, hy, anti_neg_r, h.aa]
    · cases hx : p x <;> simp [Hubbard.shiba, hx, anti_neg_l, h.cc]
    · have hxy : x ≠ y := hne.resolve_right (not_not.mpr rfl)
      have he : anti (star (c x down)) (c y down) = 0 :=
        (anti_comm ..).trans (h.off y down x down (.inl hxy.symm))
      cases hx : p x <;> cases hy : p y <;>
        simp [Hubbard.shiba, hx, hy, anti_neg_l, anti_neg_r, he]

variable (c)

def hop (x y : ι) (s : Spin) : A := star (c x s) * c y s
def num (x : ι) (s : Spin) : A := hop c x x s

theorem num_down (h : CAR c) (x : ι) :
    num (shiba c p) x down = 1 - num c x down := by
  have hd : c x down * star (c x down) = 1 - star (c x down) * c x down :=
    eq_sub_of_add_eq (h.diag x down)
  cases hx : p x <;> simp [num, hop, shiba, hx, hd]

theorem hop_down (h : CAR c) {x y : ι} (hb : p x ≠ p y) :
    hop (shiba c p) x y down = hop c y x down := by
  have hxy : x ≠ y := fun he => hb (congrArg p he)
  have he : c x down * star (c y down) = -(star (c y down) * c x down) :=
    eq_neg_of_add_eq_zero_left (h.off x down y down (.inl hxy))
  cases hx : p x <;> cases hy : p y <;>
    simp [hop, shiba, hx, hy, he] at hb ⊢

variable [Algebra ℂ A]

def spinZ (x : ι) : A := (1/2 : ℂ) • (num c x up - num c x down)
def charge (x : ι) : A := (1/2 : ℂ) • (num c x up + num c x down - 1)

def interaction (x : ι) : A :=
  (num c x up - (1/2 : ℂ) • (1 : A)) * (num c x down - (1/2 : ℂ) • (1 : A))

def bond (x y : ι) : A :=
  hop c x y up + hop c x y down + (hop c y x up + hop c y x down)

def flux (x y : ι) (s : Spin) : A :=
  (-Complex.I / 2) • (hop c x y s - hop c y x s)

def spinCurrent (x y : ι) : A := flux c x y up - flux c x y down
def chargeCurrent (x y : ι) : A := flux c x y up + flux c x y down

/-- Equation (1.1), with each undirected bond listed once. -/
def hamiltonian (sites : Finset ι) (bonds : Finset (ι × ι)) (U μ h : ℝ) : A :=
  -(∑ e ∈ bonds, bond c e.1 e.2) + (U : ℂ) • (∑ x ∈ sites, interaction c x)
    - (2 * (μ : ℂ)) • (∑ x ∈ sites, charge c x)
    - (2 * (h : ℂ)) • (∑ x ∈ sites, spinZ c x)

theorem spinZ_shiba (hc : CAR c) (x : ι) : spinZ (shiba c p) x = charge c x := by
  unfold spinZ charge
  rw [num_down c p hc, show num (shiba c p) x up = num c x up from rfl]
  congr 1
  abel

theorem charge_shiba (hc : CAR c) (x : ι) : charge (shiba c p) x = spinZ c x := by
  rw [← spinZ_shiba (shiba c p) p (hc.shiba p), shiba_twice]

theorem interaction_shiba (hc : CAR c) (x : ι) :
    interaction (shiba c p) x = -interaction c x := by
  unfold interaction
  rw [num_down c p hc, show num (shiba c p) x up = num c x up from rfl, ← mul_neg]
  congr 1
  module

omit [Algebra ℂ A] in
theorem bond_shiba (hc : CAR c) {x y : ι} (hb : p x ≠ p y) :
    bond (shiba c p) x y = bond c x y := by
  unfold bond
  rw [hop_down c p hc hb, hop_down c p hc hb.symm]
  change hop c x y up + _ + (hop c y x up + _) = _
  abel

theorem current_shiba (hc : CAR c) {x y : ι} (hb : p x ≠ p y) :
    spinCurrent (shiba c p) x y = chargeCurrent c x y := by
  unfold spinCurrent chargeCurrent flux
  rw [hop_down c p hc hb, hop_down c p hc hb.symm, ← neg_sub (hop c x y down),
    smul_neg, sub_neg_eq_add]
  rfl

theorem hamiltonian_shiba (hc : CAR c) (sites : Finset ι) (bonds : Finset (ι × ι))
    (hb : ∀ e ∈ bonds, p e.1 ≠ p e.2) (U μ h : ℝ) :
    hamiltonian (shiba c p) sites bonds U μ h = hamiltonian c sites bonds (-U) h μ := by
  have hB : (∑ e ∈ bonds, bond (shiba c p) e.1 e.2) = ∑ e ∈ bonds, bond c e.1 e.2 :=
    Finset.sum_congr rfl fun e he => bond_shiba c p hc (hb e he)
  simp only [hamiltonian, hB, interaction_shiba c p hc, spinZ_shiba c p hc,
    charge_shiba c p hc, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_smul, smul_neg]
  abel

end Hubbard

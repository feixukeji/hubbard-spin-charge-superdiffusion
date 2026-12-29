module

public import Hubbard.AuxResidual
public import Hubbard.LineRingWindowBonds
public import Hubbard.FockGeneration

/-!
# Physical time reversal for the spin auxiliary matrices

The real spin rotation sends the two annihilators to the down annihilator
and the negative up annihilator. Composing with entrywise conjugation gives
the physical time reversal. After a physical adjoint this is a rotation
and a transpose, both of which preserve the zero-field ring expectation.
-/

@[expose] public section
noncomputable section
open scoped Matrix
namespace Hubbard.AuxReversal
open Fock CARTrace Spin AuxSplit AuxPhysical
open Line.Rotation (rotate spin_sum)

def spinMatrix : Matrix Spin Spin ℂ := Matrix.of fun s t =>
  match s, t with
  | up, down => 1
  | down, up => -1
  | _, _ => 0

def turn : Line.Rotation.Group := by
  refine ⟨spinMatrix, ?_, ?_⟩ <;> apply Matrix.ext <;> intro s t <;>
    cases s <;> cases t <;>
    simp [Matrix.mul_apply, Matrix.star_apply, spin_sum, spinMatrix]

variable {L : ℕ}

abbrev Graph (X Y : Chain.Space L) :=
  Matches annihilator (rotate turn annihilator) Set.univ X Y

theorem exists_image (X : Chain.Space L) : ∃ Y, Graph X Y := by
  have h : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    exact ⟨_, Matches.gen hi s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Matches.one.smul z⟩
  | add _ _ _ _ h k =>
    obtain ⟨_, hx⟩ := h
    obtain ⟨_, hy⟩ := k
    exact ⟨_, hx.add hy⟩
  | mul _ _ _ _ h k =>
    obtain ⟨_, hx⟩ := h
    obtain ⟨_, hy⟩ := k
    exact ⟨_, hx.mul hy⟩
  | star _ _ h =>
    obtain ⟨_, hx⟩ := h
    exact ⟨_, hx.star⟩

theorem image_eq {X Y : Chain.Space L} (h : Graph X Y) : (exists_image X).choose = Y :=
  (exists_image X).choose_spec.unique_right h (car_chain L) (Line.Rotation.car turn (car_chain L))

def rot : Chain.Space L →⋆ₐ[ℂ] Chain.Space L where
  toFun X := (exists_image X).choose
  map_one' := image_eq Matches.one
  map_zero' := image_eq Matches.zero
  map_add' X Y := image_eq ((exists_image X).choose_spec.add (exists_image Y).choose_spec)
  map_mul' X Y := image_eq ((exists_image X).choose_spec.mul (exists_image Y).choose_spec)
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact image_eq (Matches.one.smul z)
  map_star' X := image_eq (exists_image X).choose_spec.star

theorem rot_gen (i : Fin L) (s : Spin) :
    rot (annihilator i s) = rotate turn annihilator i s :=
  image_eq (Matches.gen (Set.mem_univ i) s)

theorem rot_H (I : Finset (Fin L)) (B : Finset (Fin L × Fin L)) (U μ : ℝ) :
    rot (hamiltonian annihilator I B U μ 0) = hamiltonian annihilator I B U μ 0 := by
  refine Eq.trans ?_ (Line.Rotation.invariant turn annihilator (car_chain L) I B U μ)
  simp only [hamiltonian, bond, interaction, charge, spinZ, num, hop, map_add, map_sub,
    map_mul, map_one, map_neg, map_smul, map_star, map_sum, rot_gen]

theorem rot_expect (p : Line.Model) (hh : p.h = 0) (X : Chain.Space L) :
    Line.ringExpect p (rot X) = Line.ringExpect p X := by
  have h : Graph (Line.ringH p L) (rot (Line.ringH p L)) := (exists_image _).choose_spec
  rw [Line.ringH, hh, rot_H] at h
  have hk : Graph (Line.ringH p L) (Line.ringH p L) := by rw [Line.ringH, hh]; exact h
  exact (hk.gibbs_eq (exists_image X).choose_spec (car_chain L)
    (Line.Rotation.car turn (car_chain L)) p.β).symm

/-- Anti-linear on scalars, multiplicative on physical observables. -/
def time : Chain.Space L →+* Chain.Space L where
  toFun X := rot (star X)ᵀ
  map_zero' := by simp
  map_one' := by simp
  map_add' X Y := by rw [star_add, Matrix.transpose_add, map_add]
  map_mul' X Y := by rw [star_mul, Matrix.transpose_mul, map_mul]

theorem time_apply (X : Chain.Space L) : time X = rot (star X)ᵀ := rfl

theorem time_smul (z : ℂ) (X : Chain.Space L) : time (z • X) = star z • time X := by
  rw [time_apply, star_smul, Matrix.transpose_smul, map_smul, time_apply]

theorem time_star (X : Chain.Space L) : time (star X) = star (time X) := by
  rw [time_apply, time_apply, ← map_star]
  exact congrArg rot (Matrix.conjTranspose_transpose_eq_transpose_conjTranspose (star X)).symm

theorem time_expect_star (p : Line.Model) (hh : p.h = 0) (X : Chain.Space L) :
    Line.ringExpect p (time (star X)) = Line.ringExpect p X := by
  rw [time_apply, star_star, rot_expect p hh]
  have hw : (Thermal.boltzmann p.β (Line.ringH p L))ᵀ =
      Thermal.boltzmann p.β (Line.ringH p L) := by
    rw [Thermal.boltzmann, ← Matrix.exp_transpose, Matrix.transpose_smul,
      Line.RingWindow.ring_transpose]
  rw [Line.ringExpect, Line.ringExpect, Thermal.gibbs, Thermal.gibbs,
    ← Matrix.trace_transpose (_ * X), Matrix.transpose_mul, hw, Matrix.trace_mul_comm]

theorem time_up (i : Fin L) : time (annihilator i up) = annihilator i down := by
  rw [time_apply, ← Line.TimeReversal.lower_transpose, Matrix.transpose_transpose, rot_gen]
  simp [rotate, spin_sum, turn, spinMatrix]

theorem time_down (i : Fin L) : time (annihilator i down) = -annihilator i up := by
  rw [time_apply, ← Line.TimeReversal.lower_transpose, Matrix.transpose_transpose, rot_gen]
  simp [rotate, spin_sum, turn, spinMatrix]

theorem time_ham (U μ : ℝ) (l r : ℕ) :
    time (AuxEndpoint.ham (L := L) annihilator U μ l r) = AuxEndpoint.ham annihilator U μ l r := by
  unfold AuxEndpoint.ham
  rw [time_apply, (car_chain L).hamiltonian_selfAdjoint]
  refine Eq.trans (congrArg rot ?_) (rot_H _ _ U μ)
  simp only [hamiltonian, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_sum, Line.TimeReversal.bond_transpose,
    Line.Rotation.onsite _ (car_chain L), Matrix.transpose_mul, charge, spinZ, num,
    Matrix.transpose_one, Line.TimeReversal.hop_transpose]

theorem time_bilinear (x y : Fin L) (a : Fin 3) :
    time (bilinear annihilator x y a) = -bilinear annihilator x y a := by
  fin_cases a <;>
    simp [bilinear, Yangian.E, time_smul, time_star, time_up, time_down, Complex.conj_I] <;>
    module

theorem time_spin (x : Fin L) (a : Fin 3) :
    time (S annihilator x a) = -S annihilator x a := time_bilinear x x a

theorem time_current (x y : Fin L) (a : Fin 3) :
    time (j annihilator x y a) = j annihilator x y a := by
  simp only [j, Pi.smul_apply, Pi.sub_apply, time_smul, map_sub, time_bilinear,
    Complex.star_def, Complex.conj_I, neg_sub_neg, neg_smul, ← smul_neg, neg_sub]

end Hubbard.AuxReversal

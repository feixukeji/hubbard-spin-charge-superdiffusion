module

public import Hubbard.LineRotationCAR
public import Hubbard.ChainTranslation
public import Hubbard.LineStateKMS

/-!
# Spin rotations commute with finite Gibbs expectations and real dynamics

The common CAR trace compares the original and rotated annihilators
on each physical box. No assumption of a limiting symmetry is needed.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.Rotation
open Fock CARTrace Spin

def Related (U : Group) (X Y : Family) : Prop :=
  ∀ᶠ n in atTop, Matches annihilator (rotate U annihilator) Set.univ (X n) (Y n)

variable (U : Group)

theorem same_H (p : Model) (hh : p.h = 0) (n : ℕ) :
    Matches annihilator (rotate U annihilator) Set.univ
      (Chain.H (2*n+1) p.U p.μ p.h) (Chain.H (2*n+1) p.U p.μ p.h) := by
  have h := Yangian.same_H (L := 2*n+1) (rotate U annihilator) p.U p.μ 0
  rw [invariant U _ (car_chain _)] at h
  rw [hh]
  exact h

theorem Related.one : Related U 1 1 := Eventually.of_forall fun _ => Matches.one

theorem Related.destroy (i : ℤ) (s : Spin) :
    Related U (Line.destroy i s)
      (U.val s up • Line.destroy i up + U.val s down • Line.destroy i down) := by
  refine Eventually.of_forall fun n => ?_
  have h := Matches.gen (c := @annihilator (2*n+1)) (d := rotate U annihilator)
    (Set.mem_univ (site n i)) s
  rw [rotate, spin_sum] at h
  exact h

variable {U} {X Y A B : Family}

theorem Related.add (h : Related U X Y) (g : Related U A B) : Related U (X+A) (Y+B) := by
  filter_upwards [h, g] with n hn gn
  exact hn.add gn

theorem Related.mul (h : Related U X Y) (g : Related U A B) : Related U (X*A) (Y*B) := by
  filter_upwards [h, g] with n hn gn
  exact hn.mul gn

theorem Related.adjoint (h : Related U X Y) : Related U (star X) (star Y) := by
  filter_upwards [h] with n hn
  exact hn.star

theorem Related.smul (h : Related U X Y) (z : ℂ) : Related U (z • X) (z • Y) := by
  filter_upwards [h] with n hn
  exact hn.smul z

theorem Related.norm_eq (h : Related U X Y) (hx : Quasi X) (hy : Quasi Y) :
    ‖ofQuasi hx‖ = ‖ofQuasi hy‖ := by
  refine tendsto_nhds_unique hx.tendsto_norm_ofQuasi (hy.tendsto_norm_ofQuasi.congr' ?_)
  filter_upwards [h] with n hn
  exact (hn.norm_eq (car_chain _) (car U (car_chain _))).symm

theorem Related.act (h : Related U X Y) (p : Model) (hh : p.h = 0) (t : ℝ) :
    Related U (act p (Complex.I * t) X) (act p (Complex.I * t) Y) := by
  filter_upwards [h] with n hn
  rw [act_evolve, act_evolve]
  have hm := same_H U p hh n
  exact ((hm.smul (Complex.I * (t:ℂ))).exp.mul hn).mul (hm.smul (-Complex.I * (t:ℂ))).exp

theorem Related.state (h : Related U X Y) (p : Model) (hh : p.h = 0) (hx : Quasi X)
    (hy : Quasi Y) : state p (ofQuasi hx) = state p (ofQuasi hy) := by
  refine tendsto_nhds_unique (hx.tendsto_state p) ((hy.tendsto_state p).congr' ?_)
  filter_upwards [h] with n hn
  rw [finite, finite, expect, expect, H_full]
  exact ((same_H U p hh n).gibbs_eq hn (car_chain _) (car U (car_chain _)) p.β).symm

end Hubbard.Line.Rotation

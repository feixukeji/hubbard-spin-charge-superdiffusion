module

public import Hubbard.SectorWeightSupport

/-!
# Transporting a lower bound by a conserved raising or lowering operator

The source and target projections of a finite matrix commuting with the
Hamiltonian have equal thermal weights. A partial inverse suffices, so no
choice of an orthonormal basis inside each energy level is needed.
-/

@[expose] public section
noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Thermal

variable {L : ℕ} {X P Q H : Chain.Space L}

def source (X : Chain.Space L) :=
  support (star X * X) (by rw [star_mul, star_star])

theorem source_self (X : Chain.Space L) : star (source X) = source X := support_self _

theorem source_sq (X : Chain.Space L) : source X * source X = source X := support_sq _

theorem source_eq (X : Chain.Space L) : X * source X = X :=
  support_of_square_le _ (le_refl _)

theorem source_star (X : Chain.Space L) : source (star X) * X = X := by
  simpa only [star_mul, source_self, star_star] using congrArg star (source_eq (star X))

theorem target_eq {R : Chain.Space L} (hR : star X * X * R = source X) :
    source (star X) = X * R * star X := by
  have ht : star (star X) * star X * (X * R * star X) = star (star X) * star X := by
    rw [star_star, mul_assoc X (star X), ← mul_assoc (star X), ← mul_assoc (star X),
      hR, ← mul_assoc X, source_eq]
  obtain ⟨S, _, hS⟩ := support_inverse (K := star (star X) * star X)
    (by rw [star_mul, star_star])
  change S * _ = source (star X) at hS
  have he := congrArg (fun Y => S * Y) ht
  rw [← mul_assoc S, hS, ← mul_assoc, ← mul_assoc, source_star] at he
  exact he.symm

theorem gibbs_source (β : ℝ) (hh : star H = H) (h : Commute H X) :
    gibbs β H (source X) = gibbs β H (source (star X)) := by
  obtain ⟨R, hR, _⟩ := support_inverse (K := star X * X) (by rw [star_mul, star_star])
  change star X * X * R = source X at hR
  rw [gibbs, gibbs, target_eq hR, ← hR]
  have hx : Commute (boltzmann β H) (star X) := by
    have h' := congrArg star h.eq
    rw [star_mul, star_mul, hh] at h'
    exact ((show Commute H (star X) from h'.symm).smul_left (-(β : ℂ))).exp_left
  rw [mul_assoc (star X) X R, ← mul_assoc (boltzmann β H) (star X), hx.eq,
    mul_assoc (star X), Matrix.trace_mul_comm (star X), mul_assoc (boltzmann β H)]

theorem source_dominates (hp : star P = P) (hp2 : P*P=P)
    (h : P ≤ star X * X) : P ≤ source X := by
  have he : P * source X = P := support_of_square_le _ (by rw [hp, hp2]; exact h)
  exact projection_le hp hp2 (source_self _) (source_sq _)
    (by simpa only [star_mul, hp, source_self] using congrArg star he)

theorem target_le (hq : star Q = Q) (hq2 : Q*Q=Q) (h : Q*X=X) : source (star X) ≤ Q := by
  obtain ⟨R,hR,_⟩ := support_inverse (K := star X * X) (by rw [star_mul, star_star])
  exact projection_le (source_self _) (source_sq _) hq hq2
    (by rw [target_eq (X := X) hR, ← mul_assoc, ← mul_assoc, h])

theorem gibbs_transfer (β : ℝ) (hh : star H = H) (hc : Commute H X)
    (hp : star P = P) (hp2 : P * P = P) (hq : star Q = Q) (hq2 : Q * Q = Q)
    (h : P ≤ star X * X) (ht : Q * X = X) :
    (gibbs β H P).re ≤ (gibbs β H Q).re := by
  apply (gibbs_mono β hh (source_dominates hp hp2 h)).trans
  rw [gibbs_source β hh hc]
  exact gibbs_mono β hh (target_le hq hq2 ht)

end Hubbard.Sector

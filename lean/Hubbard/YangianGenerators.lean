module

public import Hubbard.YangianOperators

/-!
# Infinite-volume CAR formulas for the Yangian observables
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Yangian

variable (x y : ℤ) (s t : Spin)

theorem EAt_eq :
    ofQuasi (EAt_local x y s t).quasi = E annihilate x s y t := by
  rw [E, annihilate, annihilate, ← ofQuasi_star, ← ofQuasi_mul]
  rfl

theorem SAt_eq :
    ofQuasi (SAt_local x s).quasi = S annihilate x s := EAt_eq x x s (opp s)

theorem JAt_eq :
    ofQuasi (JAt_local x s).quasi = J annihilate x (x+1) s := by
  rw [J, ← EAt_eq, ← EAt_eq, ← ofQuasi_sub, ← ofQuasi_smul]
  rfl

theorem JSOp_eq : JSOp x y = JS3 annihilate x (x+1) y := by
  rw [JS3, cross, ← JAt_eq, ← SAt_eq, ← JAt_eq, ← SAt_eq, ← ofQuasi_mul,
    ← ofQuasi_mul, ← ofQuasi_sub, ← ofQuasi_smul]
  rfl

theorem COp_eq : COp x y = C3 annihilate x y := by
  rw [C3, cross, ← SAt_eq, ← SAt_eq, ← SAt_eq, ← SAt_eq, ← ofQuasi_mul,
    ← ofQuasi_mul, ← ofQuasi_sub, ← ofQuasi_smul]
  rfl

theorem AOp_eq : AOp x = A3 annihilate x (x+1) := by
  change AOp x = cross (S annihilate x) (J annihilate x (x+1)) - JS3 annihilate x (x+1) (x+1)
  rw [← JSOp_eq, cross, ← SAt_eq, ← JAt_eq, ← SAt_eq, ← JAt_eq, ← ofQuasi_mul,
    ← ofQuasi_mul, ← ofQuasi_sub, ← ofQuasi_smul, JSOp, ← ofQuasi_sub]
  rfl

end Hubbard.Line

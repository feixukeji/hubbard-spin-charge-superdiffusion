module

public import Hubbard.LineRotationMatrices

/-!
# Isotropy and orthogonality for pairs of vector observables

The two complex spinor matrices induce signed permutations of Cartesian
components. Invariance under these permutations proves the scalar
contraction identity for any pair of vector observables, also at distinct
times or sites.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open Rotation

structure Covariant (A : Axis → ChainAlg) : Prop where
  px : spinRotation phaseRot (A .x) = A .y
  py : spinRotation phaseRot (A .y) = -A .x
  pz : spinRotation phaseRot (A .z) = A .z
  sx : spinRotation swapRot (A .x) = A .z
  sy : spinRotation swapRot (A .y) = -A .y
  sz : spinRotation swapRot (A .z) = A .x

theorem covariant_bilinear (x y : ℤ) : Covariant (fun a => axisBilinear a x y) :=
  ⟨phase_x _ _, phase_y _ _, phase_z _ _, swap_x _ _, swap_y _ _, swap_z _ _⟩

theorem covariant_spinAxis (x : ℤ) : Covariant (fun a => spinAxis a x) := by
  simp_rw [spinAxis_eq_bilinear]
  exact covariant_bilinear _ _

theorem covariant_currentAxis (x : ℤ) : Covariant (fun a => currentAxis a x) := by
  constructor <;>
    simp only [currentAxis_eq_bilinear, map_smul, map_sub, phase_x, phase_y, phase_z,
      swap_x, swap_y, swap_z, neg_sub_neg, ← smul_neg, neg_sub]

variable {A B : Axis → ChainAlg} (p : Model) (hh : p.h = 0)
include hh

theorem Covariant.flow (hA : Covariant A) (t : ℝ) :
    Covariant (fun a => Line.flow p t (A a)) := by
  constructor <;> simp only [spinRotation_flow p hh, hA.px, hA.py, hA.pz, hA.sx, hA.sy,
    hA.sz, map_neg]

theorem Covariant.contract (hA : Covariant A) (hB : Covariant B) (a b : Axis) :
    state p (A a * B b) = if a = b then state p (A .z * B .z) else 0 := by
  have hp (a b : Axis) := state_spinRotation p hh phaseRot (A a * B b)
  have hs (a b : Axis) := state_spinRotation p hh swapRot (A a * B b)
  simp only [map_mul] at hp hs
  have pxz := hp .x .z
  have pyz := hp .y .z
  have pzx := hp .z .x
  have pzy := hp .z .y
  simp only [hA.px, hA.py, hA.pz, hB.px, hB.py, hB.pz, neg_mul, mul_neg, map_neg]
    at pxz pyz pzx pzy
  have xz := neg_eq_self.mp (pyz.trans pxz)
  have yz := pxz.trans xz
  have zx := neg_eq_self.mp (pzy.trans pzx)
  have zy := pzx.trans zx
  have xx := hs .x .x
  have xy := hs .x .y
  have yx := hs .y .x
  have yy := hp .x .x
  simp only [hA.sx, hA.sy, hB.sx, hB.sy, hA.px, hB.px, neg_mul, mul_neg, map_neg,
    yz, zy, neg_zero] at xx xy yx yy
  cases a <;> cases b <;> simp [xz, yz, zx, zy, ← xy, ← yx, yy, ← xx]

theorem state_spinAxis_mul_spinAxis (a b : Axis) (x y : ℤ) :
    state p (spinAxis a x * spinAxis b y) =
      if a = b then state p (densityOp .spin x * densityOp .spin y) else 0 :=
  (covariant_spinAxis x).contract p hh (covariant_spinAxis y) a b

theorem state_spinAxis_mul_currentAxis (a b : Axis) (x y : ℤ) :
    state p (spinAxis a x * currentAxis b y) =
      if a = b then state p (densityOp .spin x * currentOp .spin y) else 0 :=
  (covariant_spinAxis x).contract p hh (covariant_currentAxis y) a b

theorem state_currentAxis_mul_spinAxis (a b : Axis) (x y : ℤ) :
    state p (currentAxis a x * spinAxis b y) =
      if a = b then state p (currentOp .spin x * densityOp .spin y) else 0 :=
  (covariant_currentAxis x).contract p hh (covariant_spinAxis y) a b

theorem state_currentAxis_mul_currentAxis (a b : Axis) (x y : ℤ) :
    state p (currentAxis a x * currentAxis b y) =
      if a = b then state p (currentOp .spin x * currentOp .spin y) else 0 :=
  (covariant_currentAxis x).contract p hh (covariant_currentAxis y) a b

end Hubbard.Line

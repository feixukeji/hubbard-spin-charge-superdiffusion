module

public import Hubbard.LineRotationAxis
public import Hubbard.YangianGenerators

/-!
# Local representatives and the three continuity equations
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line
open Yangian Spin

def spinAxisAt (a : Axis) (x : ℤ) : Family :=
  match a with
  | .x => (1/2 : ℂ) • (SAt x up + SAt x down)
  | .y => (-Complex.I/2) • (SAt x up - SAt x down)
  | .z => densityAt .spin x

def currentAxisAt (a : Axis) (x : ℤ) : Family :=
  match a with
  | .x => (1/2 : ℂ) • (JAt x up + JAt x down)
  | .y => (-Complex.I/2) • (JAt x up - JAt x down)
  | .z => currentAt .spin x

variable (a : Axis) (x y : ℤ)

theorem spinAxisAt_local : Local (spinAxisAt a x) := by
  cases a
  · exact ((SAt_local x up).add (SAt_local x down)).smul _
  · exact ((SAt_local x up).sub (SAt_local x down)).smul _
  · exact densityAt_local .spin x

theorem currentAxisAt_local : Local (currentAxisAt a x) := by
  cases a
  · exact ((JAt_local x up).add (JAt_local x down)).smul _
  · exact ((JAt_local x up).sub (JAt_local x down)).smul _
  · exact currentAt_local .spin x

theorem spinAxisAt_eq : ofQuasi (spinAxisAt_local a x).quasi = spinAxis a x := by
  cases a with
  | x => rw [spinAxis, ← SAt_eq, ← SAt_eq, ← ofQuasi_add, ← ofQuasi_smul]; rfl
  | y => rw [spinAxis, ← SAt_eq, ← SAt_eq, ← ofQuasi_sub, ← ofQuasi_smul]; rfl
  | z => rfl

theorem currentAxisAt_eq : ofQuasi (currentAxisAt_local a x).quasi = currentAxis a x := by
  cases a with
  | x => rw [currentAxis, ← JAt_eq, ← JAt_eq, ← ofQuasi_add, ← ofQuasi_smul]; rfl
  | y => rw [currentAxis, ← JAt_eq, ← JAt_eq, ← ofQuasi_sub, ← ofQuasi_smul]; rfl
  | z => rfl

theorem JSOp_eq_axis :
    JSOp x y = currentAxis .x x * spinAxis .y y - currentAxis .y x * spinAxis .x y := by
  rw [JSOp_eq, JS3, cross]
  simp only [currentAxis, spinAxis, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    sub_mul, mul_sub]
  module

theorem COp_eq_axis :
    COp x y = spinAxis .x x * spinAxis .y y - spinAxis .y x * spinAxis .x y := by
  rw [COp_eq, C3, cross]
  simp only [spinAxis, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
  module

variable (p : Model)

theorem spinAxis_mem (p : Model) (a : Axis) (x : ℤ) : spinAxis a x ∈ lineSpan p := by
  rw [← spinAxisAt_eq]
  exact local_mem_span p (spinAxisAt_local a x)

theorem currentAxis_mem (p : Model) (a : Axis) (x : ℤ) : currentAxis a x ∈ lineSpan p := by
  rw [← currentAxisAt_eq]
  exact local_mem_span p (currentAxisAt_local a x)

theorem spinAxis_delta (p : Model) (hh : p.h = 0) (a : Axis) (x : ℤ) :
    Complex.I • ofQuasi ((spinAxisAt_local a x).delta_local p).quasi =
      currentAxis a (x-1) - currentAxis a x := by
  rw [← currentAxisAt_eq, ← currentAxisAt_eq, ← ofQuasi_sub, ← ofQuasi_smul]
  refine ofQuasi_congr _ _ ((eventually_ge_atTop (x.natAbs+1)).mono fun n hn => ?_)
  have hd (s : Spin) := SAt_delta p x hh hn s
  have hd' (s : Spin) :
      Complex.I • (H p n (box n) * SAt x s n - SAt x s n * H p n (box n)) =
        JAt (x-1) s n - JAt x s n := hd s
  cases a
  · simp only [spinAxisAt, currentAxisAt, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      delta, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    rw [← smul_sub, smul_comm Complex.I,
      show ∀ a b c d : Mat n, a+b-(c+d) = (a-c)+(b-d) from fun _ _ _ _ => by abel,
      smul_add, hd', hd']
    module
  · simp only [spinAxisAt, currentAxisAt, Pi.smul_apply, Pi.sub_apply,
      delta, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [← smul_sub, smul_comm Complex.I,
      show ∀ a b c d : Mat n, a-b-(c-d) = (a-c)-(b-d) from fun _ _ _ _ => by abel,
      smul_sub, hd', hd']
    module
  · exact densityAt_delta p .spin x hn

theorem hasDerivAt_spinAxis (p : Model) (hh : p.h = 0) (a : Axis) (x : ℤ) (t : ℝ) :
    HasDerivAt (fun s => flow p s (spinAxis a x))
      (flow p t (currentAxis a (x-1) - currentAxis a x)) t := by
  rw [← spinAxis_delta p hh a x, map_smul, ← spinAxisAt_eq]
  exact (spinAxisAt_local a x).hasDerivAt_flow p t

end Hubbard.Line


module

public import Hubbard.LineRotationLocal
public import Hubbard.YangianMode
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local products in the generator domain of the infinite Hubbard chain

The generator is computed inside the infinite CAR algebra. Locality and
uniqueness of derivatives then transport the result to every momentum
space, in particular to the physical current flow at momentum zero.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic
open CARTrace

/-- The Jordan product uses the two orders, also on overlapping supports. -/
def jordan (X Y : ChainAlg) := (1/2 : ℂ) • (X*Y+Y*X)

theorem jordan_add (X Y Z : ChainAlg) : jordan (X+Y) Z = jordan X Z + jordan Y Z := by
  simp only [jordan,add_mul,mul_add,smul_add]
  abel

theorem jordan_sub (X Y Z : ChainAlg) : jordan (X-Y) Z = jordan X Z - jordan Y Z := by
  simp only [jordan,sub_mul,mul_sub,smul_sub,smul_add]
  abel

theorem jordan_smul (c : ℂ) (X Y : ChainAlg) : jordan (c • X) Y = c • jordan X Y := by
  rw [jordan,jordan,smul_mul_assoc,mul_smul_comm,← smul_add,smul_comm]

theorem jordan_sub_right (X Y Z : ChainAlg) : jordan X (Y-Z) = jordan X Y - jordan X Z := by
  simp only [jordan,sub_mul,mul_sub,smul_sub,smul_add]
  abel

structure Derives (p : Model) (X DX : ChainAlg) : Prop where
  mem : X ∈ alg annihilate Set.univ
  deriv : HasDerivAt (fun s => flow p s X) DX 0

namespace Derives
variable {p : Model} {X DX Y DY : ChainAlg}

theorem in_span (h : Derives p X DX) : X ∈ lineSpan p := alg_mem_span p h.mem

theorem identify (h : Derives p X DX) {A : Family} (ha : Local A)
    (he : ofQuasi ha.quasi = X) : Complex.I • ofQuasi (ha.delta_local p).quasi = DX := by
  subst X
  simpa only [flow_zero] using (ha.hasDerivAt_flow p 0).unique h.deriv

theorem derivative_mem (h : Derives p X DX) : DX ∈ alg annihilate Set.univ := by
  obtain ⟨A,ha,he,_⟩ := exists_supported_local h.mem
  rw [← h.identify ha he]
  exact (alg _ _).smul_mem (ha.delta_local p).mem_alg _

theorem derivative_span (h : Derives p X DX) : DX ∈ lineSpan p :=
  alg_mem_span p h.derivative_mem

theorem at_time (h : Derives p X DX) (t : ℝ) :
    HasDerivAt (fun s => flow p s X) (flow p t DX) t := by
  obtain ⟨A,ha,he,_⟩ := exists_supported_local h.mem
  rw [← h.identify ha he, ← he, map_smul]
  exact ha.hasDerivAt_flow p t

theorem mode (h : Derives p X DX) (k t : ℝ) :
    HasDerivAt (fun s => modeFlow p k s (vector p k h.in_span))
      (modeFlow p k t (vector p k h.derivative_span)) t := by
  obtain ⟨A,ha,he,_⟩ := exists_supported_local h.mem
  have he' := h.identify ha he
  subst X DX
  rw [vector_smul, map_smul]
  exact ha.hasDerivAt_modeFlow p k t

theorem generates (h : Derives p X DX) :
    (yangianFlow p).Generates (vector p 0 h.in_span) (vector p 0 h.derivative_span) := by
  change HasDerivAt (fun s => modeFlow p 0 s _) _ 0
  simpa only [modeFlow_zero] using h.mode 0 0

theorem zero : Derives p 0 0 := by
  refine ⟨zero_mem _,?_⟩
  simpa only [map_zero] using hasDerivAt_const (0:ℝ) (0:ChainAlg)

theorem one : Derives p 1 0 := by
  refine ⟨one_mem _,?_⟩
  simpa only [map_one] using hasDerivAt_const (0:ℝ) (1:ChainAlg)

theorem add (h : Derives p X DX) (g : Derives p Y DY) : Derives p (X+Y) (DX+DY) := by
  refine ⟨add_mem h.mem g.mem,?_⟩
  simpa only [map_add] using! h.deriv.add g.deriv

theorem sub (h : Derives p X DX) (g : Derives p Y DY) : Derives p (X-Y) (DX-DY) := by
  refine ⟨sub_mem h.mem g.mem,?_⟩
  simpa only [map_sub] using! h.deriv.sub g.deriv

theorem smul (h : Derives p X DX) (c : ℂ) : Derives p (c • X) (c • DX) := by
  refine ⟨(alg _ _).smul_mem h.mem c,?_⟩
  simpa only [map_smul] using! h.deriv.const_smul c

theorem mul (h : Derives p X DX) (g : Derives p Y DY) :
    Derives p (X*Y) (DX*Y+X*DY) := by
  refine ⟨mul_mem h.mem g.mem,?_⟩
  simpa only [map_mul,flow_zero] using! h.deriv.mul g.deriv

theorem symm_mul (h : Derives p X DX) (g : Derives p Y DY) :
    Derives p (jordan X Y) (jordan DX Y + jordan X DY) := by
  have e : jordan DX Y + jordan X DY =
      (1/2 : ℂ) • ((DX*Y+X*DY)+(DY*X+Y*DX)) := by
    rw [jordan,jordan,← smul_add]
    congr 1
    abel
  rw [e]
  exact ((h.mul g).add (g.mul h)).smul _

theorem sum {ι : Type*} (s : Finset ι) {f d : ι → ChainAlg}
    (hf : ∀ i ∈ s, Derives p (f i) (d i)) :
    Derives p (∑ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (p := p))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem spin (hh : p.h = 0) (a : Axis) (i : ℤ) :
    Derives p (spinAxis a i) (currentAxis a (i-1)-currentAxis a i) := by
  refine ⟨?_, by simpa only [flow_zero] using hasDerivAt_spinAxis p hh a i 0⟩
  rw [← spinAxisAt_eq]
  exact (spinAxisAt_local a i).mem_alg

theorem current (i : ℤ) :
    Derives p (currentAxis .z i) (KOp i-KOp (i-1)-(p.U:ℂ) • AOp i) :=
  ⟨(currentAt_local .spin i).mem_alg,by
    simpa only [flow_zero,currentAxis_z] using spinCurrentOp_derivative p i 0⟩

end Derives

/-- The order of the old spin factors is part of the data. The scalar
b is the normalisation per old spin. -/
abbrev Word := List (Axis × ℤ)

def old (b : ℂ) : Word → ChainAlg
  | [] => 1
  | (a,x)::w => (b • spinAxis a x) * old b w

def oldDiff (b : ℂ) : Word → ChainAlg
  | [] => 0
  | (a,x)::w => (b • (currentAxis a (x-1)-currentAxis a x)) * old b w +
      (b • spinAxis a x) * oldDiff b w

theorem derives_old {p : Model} (hh : p.h = 0) (b : ℂ) (w : Word) :
    Derives p (old b w) (oldDiff b w) := by
  induction w with
  | nil => exact .one
  | cons head w ih =>
    obtain ⟨a,x⟩ := head
    exact ((Derives.spin hh a x).smul b).mul ih

end Hubbard.Line.Cubic

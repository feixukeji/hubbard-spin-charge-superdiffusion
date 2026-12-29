module

public import Hubbard.LineLimit
public import Hubbard.LineBoxKMS
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The infinite-volume Hubbard state

The limit functional is contractive on the quasi-local representatives.
It descends to the separated completion, where its norm and its value at
the identity are both one. In particular it is positive for the canonical
C⋆ order. The KMS identity is an equality of values of this state.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard.Line

variable (p : Model) {X Y : Family}

theorem omega_add (hx : Quasi X) (hy : Quasi Y) :
    omega p (X+Y) = omega p X + omega p Y := by
  refine tendsto_nhds_unique ((hx.add hy).tendsto p)
    (((hx.tendsto p).add (hy.tendsto p)).congr ?_)
  intro n
  simp only [finite, expect, Thermal.gibbs, Pi.add_apply, mul_add, Matrix.trace_add, add_div]

theorem omega_smul (hx : Quasi X) (z : ℂ) :
    omega p (z • X) = z • omega p X := by
  refine tendsto_nhds_unique ((hx.smul z).tendsto p)
    (((hx.tendsto p).const_smul z).congr ?_)
  intro n
  simp only [finite, expect, Thermal.gibbs, Pi.smul_apply, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

@[simp] theorem omega_one : omega p 1 = 1 := by
  exact tendsto_nhds_unique (Quasi.one.tendsto p)
    (tendsto_const_nhds.congr fun n => (expect_one p n (box n)).symm)

def repState : Rep →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => omega p x.val
       map_add' := fun x y => omega_add p x.quasi y.quasi
       map_smul' := fun z x => omega_smul p x.quasi z } : Rep →ₗ[ℂ] ℂ) 1 <| by
      intro x
      rw [one_mul, ← Completion.norm_coe x]
      exact norm_omega_le p x.quasi

/-- The thermodynamic limit as a bounded complex linear functional. -/
def state : ChainAlg →L[ℂ] ℂ := (repState p).fromCompletion

@[simp] theorem state_coe (x : Rep) : state p (x : ChainAlg) = omega p x.val :=
  ContinuousLinearMap.fromCompletion_apply_coe (repState p) x

theorem state_ofQuasi (hx : Quasi X) : state p (ofQuasi hx) = omega p X :=
  state_coe p (Rep.mk hx)

theorem Quasi.tendsto_state (hx : Quasi X) :
    Tendsto (finite p X) atTop (𝓝 (state p (ofQuasi hx))) := by
  rw [state_ofQuasi]
  exact hx.tendsto p

@[simp] theorem state_one : state p 1 = 1 := by
  rw [← ofQuasi_one, state_ofQuasi, omega_one]

theorem norm_state_apply_le (x : ChainAlg) : ‖state p x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih x =>
    rw [state_coe]
    exact norm_omega_le p x.quasi

@[simp] theorem norm_state : ‖state p‖ = 1 := by
  apply le_antisymm
  · exact (state p).opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact norm_state_apply_le p x
  · simpa only [state_one, norm_one, norm_one_line, mul_one] using
      (state p).le_opNorm (1 : ChainAlg)

instance : PartialOrder ChainAlg := CStarAlgebra.spectralOrder _
instance : StarOrderedRing ChainAlg := CStarAlgebra.spectralOrderedRing _

theorem state_monotone : Monotone (state p) :=
  ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by simp)

theorem state_nonneg {x : ChainAlg} (hx : 0 ≤ x) : 0 ≤ state p x := by
  simpa only [map_zero] using state_monotone p hx

theorem state_square (x : ChainAlg) : 0 ≤ state p (star x * x) :=
  state_nonneg p (star_mul_self_nonneg x)

/-- Bundled positive functional, also usable for the GNS construction. -/
def positiveState : ChainAlg →ₚ[ℂ] ℂ :=
  .mk₀ (state p).toLinearMap (fun _ hx => state_nonneg p hx)

@[simp] theorem positiveState_apply (x : ChainAlg) :
    positiveState p x = state p x := rfl

theorem state_star (x : ChainAlg) : state p (star x) = star (state p x) :=
  map_star (positiveState p) x

theorem finite_invariant (t : ℝ) (X : Family) (n : ℕ) :
    finite p (act p (Complex.I * (t:ℂ)) X) n = finite p X n := by
  rw [finite, act, conj_evolve]
  exact Thermal.gibbs_evolve_invariant _ _ _ _

theorem omega_invariant (t : ℝ) (hx : Quasi X) :
    omega p (act p (Complex.I * (t:ℂ)) X) = omega p X :=
  tendsto_nhds_unique ((hx.act_real p t).tendsto p)
    ((hx.tendsto p).congr fun n => (finite_invariant p t X n).symm)

/-- Both thermodynamic limits in the finite-volume Gibbs relation exist.
Locality of X suffices for the complex-time value. -/
theorem omega_kms (hx : Local X) (hy : Quasi Y) :
    omega p (X * Y) = omega p (Y * act p (-(p.β : ℂ)) X) := by
  refine tendsto_nhds_unique ((hx.quasi.mul hy).tendsto p)
    (((hy.mul (hx.act_quasi p (-(p.β : ℂ)))).tendsto p).congr ?_)
  intro n
  simp only [finite, expect, Pi.mul_apply, act, conj_imaginaryEvolve]
  exact (Thermal.gibbs_kms _ _ _ _).symm

/-- Local KMS identity against an arbitrary element of the completed algebra. -/
theorem state_kms_local (hx : Local X) (y : ChainAlg) :
    state p (ofQuasi hx.quasi * y) =
      state p (y * ofQuasi (hx.act_quasi p (-(p.β : ℂ)))) := by
  induction y using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih y =>
    rw [← ofQuasi_rep y, ← ofQuasi_mul, ← ofQuasi_mul, state_ofQuasi, state_ofQuasi]
    exact omega_kms p hx y.quasi

end Hubbard.Line

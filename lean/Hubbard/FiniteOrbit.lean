module

public import Hubbard.CorrelationDynamics
public import Hubbard.Current
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Finite Gibbs Hilbert spaces and stationary matrix orbits

The finite-volume Gibbs weight is positive definite for a self-adjoint
Hamiltonian. This lets us use the matrix Hilbert--Schmidt form weighted by
that Gibbs matrix. Real-time conjugation is an isometry for this form.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite Gibbs weight is positive definite when the Hamiltonian is
self-adjoint. -/
lemma boltzmann_posDef {K : Matrix n n ℂ} (hK : star K = K) (β : ℝ) :
    (boltzmann β K).PosDef := by
  let B := (-(β : ℂ) / 2) • K
  have hs : star B = B := by
    unfold B
    rw [star_smul, hK]
    simp
  have eq : boltzmann β K = (exp B)ᴴ * exp B := by
    have hh : B + B = (-(β : ℂ)) • K := by
      unfold B
      module
    rw [boltzmann, ← hh, Matrix.exp_add_of_commute B B (Commute.refl _),
      ← Matrix.exp_conjTranspose, ← Matrix.star_eq_conjTranspose, hs]
  rw [eq]
  apply Matrix.PosDef.conjTranspose_mul_self
  exact Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp B)

/-- Adjoint commutes with real-time evolution for a self-adjoint generator. -/
lemma star_evolve_selfadjoint {K X : Matrix n n ℂ} (hK : star K = K) (t : ℝ) :
    star (evolve t K X) = evolve t K (star X) := by
  have hK' : Kᴴ = K := by
    simpa only [Matrix.star_eq_conjTranspose] using hK
  unfold evolve
  rw [star_mul, star_mul]
  simp only [Matrix.star_eq_conjTranspose]
  rw [← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
  simp [hK']
  noncomm_ring

/-- The unnormalised complex Gibbs pairing on finite matrices. -/
def thermalInnerC (β : ℝ) (K X Y : Matrix n n ℂ) : ℂ :=
  Matrix.trace (boltzmann β K * (star X * Y))

lemma thermalInnerC_evolve (K X Y : Matrix n n ℂ) (hK : star K = K) (β t : ℝ) :
    thermalInnerC β K (evolve t K X) (evolve t K Y) = thermalInnerC β K X Y := by
  unfold thermalInnerC
  rw [star_evolve_selfadjoint hK]
  rw [← evolve_mul]
  rw [← evolve_boltzmann_mul]
  rw [trace_evolve]

/-- The Gibbs pairing is the realisation of the matrix inner product induced by the Gibbs weight. -/
lemma thermalInnerC_eq_inner (K : Matrix n n ℂ) (hK : star K = K) (β : ℝ)
    (X Y : Matrix n n ℂ) :
    letI : SeminormedAddCommGroup (Matrix n n ℂ) :=
      Matrix.toMatrixSeminormedAddCommGroup n (boltzmann β K)
        (boltzmann_posDef hK β).posSemidef
    letI : InnerProductSpace ℂ (Matrix n n ℂ) :=
      Matrix.toMatrixInnerProductSpace n (boltzmann β K)
        (boltzmann_posDef hK β).posSemidef
    thermalInnerC β K X Y = inner ℂ X Y := by
  letI : SeminormedAddCommGroup (Matrix n n ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup n (boltzmann β K)
      (boltzmann_posDef hK β).posSemidef
  letI : InnerProductSpace ℂ (Matrix n n ℂ) :=
    Matrix.toMatrixInnerProductSpace n (boltzmann β K)
      (boltzmann_posDef hK β).posSemidef
  unfold thermalInnerC
  rw [show inner ℂ X Y = (Y * boltzmann β K * Xᴴ).trace by rfl]
  simp only [Matrix.star_eq_conjTranspose]
  simpa only [mul_assoc] using Matrix.trace_mul_cycle (boltzmann β K) Xᴴ Y

/-- A type synonym carrying the finite Gibbs parameters. -/
def GibbsSpace (n : Type*) (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :=
  WithLp 2 (Matrix n n ℂ)

instance instGibbsAddCommGroup (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    AddCommGroup (GibbsSpace n β K hK) := by
  change AddCommGroup (WithLp 2 (Matrix n n ℂ))
  infer_instance

instance instGibbsModuleComplex (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    Module ℂ (GibbsSpace n β K hK) := by
  change Module ℂ (WithLp 2 (Matrix n n ℂ))
  infer_instance

instance instGibbsModuleReal (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    Module ℝ (GibbsSpace n β K hK) := by
  change Module ℝ (WithLp 2 (Matrix n n ℂ))
  infer_instance

instance instGibbsScalarTower (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    IsScalarTower ℝ ℂ (GibbsSpace n β K hK) := by
  change IsScalarTower ℝ ℂ (WithLp 2 (Matrix n n ℂ))
  infer_instance

def GibbsSpace.valEquiv (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    GibbsSpace n β K hK ≃ₗ[ℂ] Matrix n n ℂ :=
  WithLp.linearEquiv 2 ℂ (Matrix n n ℂ)

noncomputable def gibbsNormed (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    NormedAddCommGroup (Matrix n n ℂ) :=
  Matrix.toMatrixNormedAddCommGroup n (boltzmann β K) (boltzmann_posDef hK β)

@[instance_reducible] noncomputable def gibbsSeminormed (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    SeminormedAddCommGroup (Matrix n n ℂ) := by
  letI : NormedAddCommGroup (Matrix n n ℂ) := gibbsNormed β K hK
  exact NormedAddCommGroup.toSeminormedAddCommGroup

@[instance_reducible] noncomputable def gibbsInnerSpace (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    @InnerProductSpace ℂ (Matrix n n ℂ) Complex.instRCLike (gibbsSeminormed β K hK) := by
  exact Matrix.toMatrixInnerProductSpace n (boltzmann β K)
    (boltzmann_posDef hK β).posSemidef

@[instance_reducible] noncomputable instance instGibbsNormed (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    NormedAddCommGroup (GibbsSpace n β K hK) := by
  letI : NormedAddCommGroup (Matrix n n ℂ) := gibbsNormed β K hK
  exact NormedAddCommGroup.induced _ _ (GibbsSpace.valEquiv β K hK).toLinearMap
    (GibbsSpace.valEquiv β K hK).injective

noncomputable instance instGibbsInner (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    @InnerProductSpace ℂ (GibbsSpace n β K hK) Complex.instRCLike
      (instGibbsNormed β K hK).toSeminormedAddCommGroup := by
  letI : SeminormedAddCommGroup (Matrix n n ℂ) := gibbsSeminormed β K hK
  letI : InnerProductSpace ℂ (Matrix n n ℂ) := gibbsInnerSpace β K hK
  exact InnerProductSpace.induced (GibbsSpace.valEquiv β K hK).toLinearMap

noncomputable instance instGibbsInnerReal (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    @InnerProductSpace ℝ (GibbsSpace n β K hK) Real.instRCLike
      (instGibbsNormed β K hK).toSeminormedAddCommGroup :=
  InnerProductSpace.complexToReal
noncomputable instance instGibbsFiniteDimensionalComplex (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    FiniteDimensional ℂ (GibbsSpace n β K hK) := by
  change FiniteDimensional ℂ (WithLp 2 (Matrix n n ℂ))
  infer_instance

noncomputable instance instGibbsFiniteDimensional (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    FiniteDimensional ℝ (GibbsSpace n β K hK) := by
  change FiniteDimensional ℝ (WithLp 2 (Matrix n n ℂ))
  infer_instance


noncomputable instance instGibbsComplete (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) :
    CompleteSpace (GibbsSpace n β K hK) := by
  exact FiniteDimensional.completeSpace ℂ (GibbsSpace n β K hK)

/-- Real-linear Heisenberg evolution on the underlying finite matrix space. -/
def evolveLinear (t : ℝ) (K : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
  { toFun := evolve t K
    map_add' := by
      intro X Y
      unfold evolve
      simp only [add_mul, mul_add]
    map_smul' := by
      intro r X
      unfold evolve
      simp only [mul_smul, RingHom.id_apply]
      rw [mul_smul_comm, smul_mul_assoc] }

/-- The same evolution transported to the Gibbs Hilbert space. -/
def gibbsEvolveLinear (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) (t : ℝ) :
    GibbsSpace n β K hK →ₗ[ℝ] GibbsSpace n β K hK := by
  let e := GibbsSpace.valEquiv β K hK
  exact (e.symm.toLinearMap.restrictScalars ℝ).comp
    ((evolveLinear t K).comp (e.toLinearMap.restrictScalars ℝ))

lemma gibbsEvolveLinear_apply (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) (t : ℝ)
    (x : GibbsSpace n β K hK) :
    GibbsSpace.valEquiv β K hK (gibbsEvolveLinear β K hK t x) =
      evolve t K (GibbsSpace.valEquiv β K hK x) := by
  rfl

def gibbsTrajectory (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K)
    (x : GibbsSpace n β K hK) (t : ℝ) : GibbsSpace n β K hK :=
  gibbsEvolveLinear β K hK t x

lemma continuous_gibbsTrajectory (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K)
    (x : GibbsSpace n β K hK) : Continuous (gibbsTrajectory β K hK x) := by
  let e := GibbsSpace.valEquiv β K hK
  rw [show gibbsTrajectory β K hK x =
      (fun t => e.symm (evolve t K (e x))) by funext t; rfl]
  apply Continuous.comp (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap)
  exact continuous_iff_continuousAt.2 (fun t =>
    (hasDerivAt_evolve_real t K (e x)).continuousAt)

lemma gibbsEvolveLinear_add (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K)
    (x : GibbsSpace n β K hK) (s t : ℝ) :
    gibbsEvolveLinear β K hK (s + t) x =
      gibbsEvolveLinear β K hK s (gibbsEvolveLinear β K hK t x) := by
  apply (GibbsSpace.valEquiv β K hK).injective
  rw [gibbsEvolveLinear_apply, gibbsEvolveLinear_apply, gibbsEvolveLinear_apply]
  rw [evolve_add]

lemma gibbsInner_evolve (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) (t : ℝ)
    (x y : GibbsSpace n β K hK) :
    inner ℂ (gibbsEvolveLinear β K hK t x) (gibbsEvolveLinear β K hK t y) =
      inner ℂ x y := by
  letI : SeminormedAddCommGroup (Matrix n n ℂ) := gibbsSeminormed β K hK
  letI : InnerProductSpace ℂ (Matrix n n ℂ) := gibbsInnerSpace β K hK
  change inner ℂ (GibbsSpace.valEquiv β K hK (gibbsEvolveLinear β K hK t x))
      (GibbsSpace.valEquiv β K hK (gibbsEvolveLinear β K hK t y)) =
    inner ℂ (GibbsSpace.valEquiv β K hK x) (GibbsSpace.valEquiv β K hK y)
  rw [gibbsEvolveLinear_apply, gibbsEvolveLinear_apply]
  rw [← thermalInnerC_eq_inner K hK β, ← thermalInnerC_eq_inner K hK β]
  exact thermalInnerC_evolve K _ _ hK β t

/-- Heisenberg evolution is a real linear isometry for the finite Gibbs form. -/
def gibbsEvolveIsometry (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K) (t : ℝ) :
    GibbsSpace n β K hK →ₛₗᵢ[(RingHom.id ℝ)] GibbsSpace n β K hK :=
  LinearIsometry.mk (gibbsEvolveLinear β K hK t) (by
    intro x
    have hs : ‖gibbsEvolveLinear β K hK t x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (gibbsInner_evolve β K hK t x x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs)

/-- Every finite Gibbs trajectory is an `Orbit` in the weighted Hilbert space. -/
theorem finiteGibbsOrbit (β : ℝ) (K : Matrix n n ℂ) (hK : star K = K)
    (x : GibbsSpace n β K hK) : Orbit (gibbsTrajectory β K hK x) := by
  constructor
  · exact continuous_gibbsTrajectory β K hK x
  · intro s
    refine ⟨gibbsEvolveIsometry β K hK s, ?_⟩
    intro t
    exact gibbsEvolveLinear_add β K hK x s t

end Thermal

namespace Chain

open Fock

/-- The total current of a finite open chain has a Gibbs-Hilbert orbit. -/
theorem finiteCurrentOrbit (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    let hH : star (H L U μ h) = H L U μ h :=
      (car_chain L).hamiltonian_selfAdjoint Finset.univ (openBonds L) U μ h
    Orbit (Thermal.gibbsTrajectory β (H L U μ h) hH
      ((Thermal.GibbsSpace.valEquiv β (H L U μ h) hH).symm (J L q))) := by
  let hH : star (H L U μ h) = H L U μ h :=
    (car_chain L).hamiltonian_selfAdjoint Finset.univ (openBonds L) U μ h
  exact Thermal.finiteGibbsOrbit β (H L U μ h) hH
    ((Thermal.GibbsSpace.valEquiv β (H L U μ h) hH).symm (J L q))

end Chain
end Hubbard






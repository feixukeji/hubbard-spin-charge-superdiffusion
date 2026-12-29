module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Approximate KMS identities from algebraic uniqueness

The elements on which the functionals converge to zero form a linear
subspace containing every twisted commutator. Any element outside this
subspace can be separated by a scalar functional vanishing on it. Exact
uniqueness applied to that functional proves the desired convergence.
Neither finite dimensionality nor uniform boundedness is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem kms_approx_on {ι : Type*} {l : Filter ι} {S : Set A} (g : A → ℂ) (δ : A → A)
    (h : ∀ F : A →ₗ[ℂ] ℂ, (∀ B ∈ S, ∀ Z ∈ S, F (B*Z) = F (Z*δ B)) →
      ∀ X ∈ S, F X = F 1 * g X)
    (f : ι → A →ₗ[ℂ] ℂ)
    (hcyc : ∀ B ∈ S, ∀ Z ∈ S,
      Tendsto (fun n => f n (B*Z) - f n (Z*δ B)) l (𝓝 0))
    {X : A} (hx : X ∈ S) :
    Tendsto (fun n => f n X - f n 1 * g X) l (𝓝 0) := by
  let L : Submodule ℂ A :=
    { carrier := {Y | Tendsto (fun n => f n Y) l (𝓝 0)}
      zero_mem' := by simp; exact tendsto_const_nhds
      add_mem' := by
        intro U V hU hV
        change Tendsto (fun n => f n U) l (𝓝 0) at hU
        change Tendsto (fun n => f n V) l (𝓝 0) at hV
        change Tendsto (fun n => f n (U+V)) l (𝓝 0)
        simpa only [map_add, add_zero] using hU.add hV
      smul_mem' := by
        intro z U hU
        change Tendsto (fun n => f n U) l (𝓝 0) at hU
        change Tendsto (fun n => f n (z • U)) l (𝓝 0)
        simpa only [map_smul, smul_zero] using hU.const_smul z }
  have hmem : X - g X • (1 : A) ∈ L := by
    by_contra hn
    obtain ⟨F, hF, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have he (B : A) (hb : B ∈ S) (Z : A) (hZ : Z ∈ S) : F (B*Z) = F (Z*δ B) := by
      rw [← sub_eq_zero, ← map_sub, ← Submodule.mem_bot ℂ, ← hz]
      apply Submodule.mem_map_of_mem
      change Tendsto (fun n => f n (B*Z - Z*δ B)) l (𝓝 0)
      simpa only [map_sub] using hcyc B hb Z hZ
    apply hF
    rw [map_sub, map_smul, smul_eq_mul, h F he X hx, mul_comm, sub_self]
  change Tendsto (fun n => f n (X - g X • (1 : A))) l (𝓝 0) at hmem
  simpa only [map_sub, map_smul, smul_eq_mul, mul_comm (g X)] using hmem

/-- Pointwise convergence of all twisted commutator errors to zero is
sufficient for convergence to the expected multiple of the Gibbs form. -/
theorem kms_approx (g : A →ₗ[ℂ] ℂ) (δ : A → A)
    (h : ∀ F : A →ₗ[ℂ] ℂ, (∀ B Z, F (B*Z) = F (Z*δ B)) → ∀ X, F X = F 1 * g X)
    (f : ℕ → A →ₗ[ℂ] ℂ)
    (hcyc : ∀ B Z, Tendsto (fun n => f n (B*Z) - f n (Z*δ B)) atTop (𝓝 0))
    (X : A) : Tendsto (fun n => f n X - f n 1 * g X) atTop (𝓝 0) :=
  kms_approx_on (S := Set.univ) g δ (fun F hF Y _ =>
    h F (fun B Z => hF B (Set.mem_univ _) Z (Set.mem_univ _)) Y) f
    (fun B _ Z _ => hcyc B Z) (Set.mem_univ X)

end Hubbard

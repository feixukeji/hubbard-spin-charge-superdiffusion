module
public import Hubbard.ThermalDynamics

/-!
# Finite-volume KMS identity

The imaginary-time conjugation is still a concrete matrix expression. The
finite Gibbs functional satisfies the KMS relation by one cyclic trace move.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix
namespace Hubbard
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Imaginary-time Heisenberg evolution at inverse temperature `β`. -/
def imaginaryEvolve (β : ℝ) (K X : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((-(β : ℂ)) • K) * X * NormedSpace.exp ((β : ℂ) • K)

lemma exp_beta_inverse (β : ℝ) (K : Matrix n n ℂ) :
    NormedSpace.exp ((β : ℂ) • K) * NormedSpace.exp ((-(β : ℂ)) • K) = 1 := by
  rw [← Matrix.exp_add_of_commute]
  · simp
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma exp_neg_beta_inverse (β : ℝ) (K : Matrix n n ℂ) :
    NormedSpace.exp ((-(β : ℂ)) • K) * NormedSpace.exp ((β : ℂ) • K) = 1 := by
  rw [← Matrix.exp_add_of_commute]
  · simp
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma imaginaryEvolve_zero (K X : Matrix n n ℂ) : imaginaryEvolve 0 K X = X := by
  simp [imaginaryEvolve]

lemma imaginaryEvolve_add (s t : ℝ) (K X : Matrix n n ℂ) :
    imaginaryEvolve (s + t) K X = imaginaryEvolve s K (imaginaryEvolve t K X) := by
  unfold imaginaryEvolve
  let Ens := NormedSpace.exp ((-(s : ℂ)) • K)
  let Ent := NormedSpace.exp ((-(t : ℂ)) • K)
  let Eps := NormedSpace.exp ((s : ℂ) • K)
  let Ept := NormedSpace.exp ((t : ℂ) • K)
  have hneg : Ens * Ent = Ent * Ens := by
    dsimp [Ens, Ent]
    exact (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right.eq
  have hpos : Eps * Ept = Ept * Eps := by
    dsimp [Eps, Ept]
    exact (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right.eq
  rw [show (-(s + t : ℝ) : ℂ) = (-s : ℂ) + (-t : ℂ) by push_cast; ring,
    show ((s + t : ℝ) : ℂ) = (s : ℂ) + (t : ℂ) by push_cast; ring,
    add_smul, add_smul, Matrix.exp_add_of_commute, Matrix.exp_add_of_commute]
  · simp only [mul_assoc]
    rw [hpos]
  · exact ((Commute.refl K).smul_left _).smul_right _
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma imaginaryEvolve_neg (t : ℝ) (K X : Matrix n n ℂ) :
    imaginaryEvolve (-t) K (imaginaryEvolve t K X) = X := by
  rw [← imaginaryEvolve_add, neg_add_cancel, imaginaryEvolve_zero]

lemma imaginaryEvolve_mul (t : ℝ) (K X Y : Matrix n n ℂ) :
    imaginaryEvolve t K (X * Y) = imaginaryEvolve t K X * imaginaryEvolve t K Y := by
  unfold imaginaryEvolve
  let Ep := NormedSpace.exp ((t : ℂ) • K)
  let En := NormedSpace.exp ((-(t : ℂ)) • K)
  have hi : Ep * En = 1 := by
    dsimp [Ep, En]
    exact exp_beta_inverse t K
  calc
    En * (X * Y) * Ep = En * (X * (Y * Ep)) := by simp only [mul_assoc]
    _ = En * (X * ((Ep * En) * (Y * Ep))) := by rw [hi, one_mul]
    _ = (En * X * Ep) * (En * Y * Ep) := by simp only [mul_assoc]

lemma imaginaryEvolve_self (t : ℝ) (K : Matrix n n ℂ) :
    imaginaryEvolve t K K = K := by
  unfold imaginaryEvolve
  let Ep := NormedSpace.exp ((t : ℂ) • K)
  let En := NormedSpace.exp ((-(t : ℂ)) • K)
  have hc : Commute K En := by
    dsimp [En]
    exact (Commute.refl K).smul_right _ |>.exp_right
  have hi : En * Ep = 1 := by
    dsimp [Ep, En]
    exact exp_neg_beta_inverse t K
  calc
    En * K * Ep = K * En * Ep := by rw [hc.eq.symm]
    _ = K * (En * Ep) := by rw [mul_assoc]
    _ = K := by rw [hi, mul_one]

lemma gibbs_imaginary_invariant (β u : ℝ) (K X : Matrix n n ℂ) :
    gibbs β K (imaginaryEvolve u K X) = gibbs β K X := by
  unfold gibbs imaginaryEvolve
  let B := boltzmann β K
  let Ep := NormedSpace.exp ((u : ℂ) • K)
  let En := NormedSpace.exp ((-(u : ℂ)) • K)
  have hcomm : Commute B Ep := by
    dsimp [B, Ep]
    exact (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right
  have hinv : Ep * En = 1 := by
    dsimp [Ep, En]
    exact exp_beta_inverse u K
  have htrace : Matrix.trace (B * (En * X * Ep)) = Matrix.trace (B * X) := by
    calc
      Matrix.trace (B * (En * X * Ep)) = Matrix.trace ((B * En * X) * Ep) := by
        congr 1
        noncomm_ring
      _ = Matrix.trace (Ep * (B * En * X)) := by
        rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((Ep * B * En) * X) := by
        congr 1
        noncomm_ring
      _ = Matrix.trace (B * X) := by
        congr 1
        calc
          Ep * B * En * X = B * Ep * En * X := by rw [← hcomm.eq]
          _ = (B * (Ep * En)) * X := by simp only [mul_assoc]
          _ = B * X := by rw [hinv, mul_one]
  rw [htrace]

lemma gibbs_imaginary_product (β u : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (imaginaryEvolve u K X * Y) =
      gibbs β K (X * imaginaryEvolve (-u) K Y) := by
  have hxy : imaginaryEvolve u K (X * imaginaryEvolve (-u) K Y) =
      imaginaryEvolve u K X * Y := by
    rw [imaginaryEvolve_mul, ← imaginaryEvolve_add, add_neg_cancel, imaginaryEvolve_zero]
  rw [← hxy, gibbs_imaginary_invariant]

/-- The finite Gibbs functional satisfies the KMS relation. -/
lemma gibbs_kms (β : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (X * Y) =
      gibbs β K (Y * imaginaryEvolve β K X) := by
  unfold gibbs imaginaryEvolve
  let B := boltzmann β K
  let E := NormedSpace.exp ((β : ℂ) • K)
  have hEB : E * B = 1 := by
    dsimp [B, E]
    exact exp_beta_inverse β K
  have htrace : Matrix.trace (B * (Y * (B * X * E))) =
      Matrix.trace (B * (X * Y)) := by
    calc
      Matrix.trace (B * (Y * (B * X * E))) =
          Matrix.trace ((B * Y * B * X) * E) := by
            congr 1
            noncomm_ring
      _ = Matrix.trace (E * (B * Y * B * X)) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (Y * B * X) := by
            congr 1
            calc
              E * (B * Y * B * X) = (E * B) * Y * B * X := by noncomm_ring
              _ = Y * B * X := by rw [hEB]; simp only [one_mul]
      _ = Matrix.trace (X * Y * B) := by
            exact Matrix.trace_mul_cycle Y B X
      _ = Matrix.trace (B * (X * Y)) := by
            simpa only [mul_assoc] using Matrix.trace_mul_comm (X * Y) B
  change Matrix.trace (B * (X * Y)) / partition β K =
    Matrix.trace (B * (Y * (B * X * E))) / partition β K
  rw [htrace]

end Thermal
end Hubbard

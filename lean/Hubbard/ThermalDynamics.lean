module

public import Hubbard.Thermal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix
namespace Hubbard
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma exp_time_add (s t : ℝ) (K : Matrix n n ℂ) :
    NormedSpace.exp ((Complex.I * ((s + t : ℝ) : ℂ)) • K) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • K) * exp ((Complex.I * (t : ℂ)) • K) := by
  rw [show Complex.I * ((s + t : ℝ) : ℂ) = Complex.I * (s : ℂ) + Complex.I * (t : ℂ) by push_cast; ring,
    add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl K).smul_left _).smul_right _

lemma evolve_zero (K X : Matrix n n ℂ) : evolve 0 K X = X := by
  simp [evolve]

lemma evolve_add (s t : ℝ) (K X : Matrix n n ℂ) :
    evolve (s + t) K X = evolve s K (evolve t K X) := by
  unfold evolve
  rw [exp_time_add, show -Complex.I * (((s + t : ℝ) : ℂ)) =
      (-Complex.I * (s : ℂ)) + (-Complex.I * (t : ℂ)) by push_cast; ring,
    add_smul, Matrix.exp_add_of_commute]
  · have hneg : Commute (NormedSpace.exp ((-Complex.I * (s : ℂ)) • K))
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)) :=
      (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right
    simp only [mul_assoc]
    rw [hneg.eq]
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma evolve_neg (t : ℝ) (K X : Matrix n n ℂ) :
    evolve (-t) K (evolve t K X) = X := by
  rw [← evolve_add, neg_add_cancel, evolve_zero]

lemma exp_time_inverse (t : ℝ) (K : Matrix n n ℂ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • K) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • K) = 1 := by
  rw [← Matrix.exp_add_of_commute]
  · simp
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma exp_time_inverse' (t : ℝ) (K : Matrix n n ℂ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • K) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • K) = 1 := by
  rw [← Matrix.exp_add_of_commute]
  · simp
  · exact ((Commute.refl K).smul_left _).smul_right _

lemma trace_evolve (t : ℝ) (K X : Matrix n n ℂ) :
    Matrix.trace (evolve t K X) = Matrix.trace X := by
  unfold evolve
  rw [Matrix.trace_mul_cycle]
  rw [exp_time_inverse]
  simp

lemma boltzmann_comm_exp (β t : ℝ) (K : Matrix n n ℂ) :
    Commute (boltzmann β K) (NormedSpace.exp ((Complex.I * (t : ℂ)) • K)) := by
  unfold boltzmann
  exact (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right

lemma boltzmann_comm_exp_neg (β t : ℝ) (K : Matrix n n ℂ) :
    Commute (boltzmann β K) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)) := by
  unfold boltzmann
  exact (((Commute.refl K).smul_left _).smul_right _).exp_left.exp_right

lemma evolve_boltzmann_mul (β t : ℝ) (K X : Matrix n n ℂ) :
    evolve t K (boltzmann β K * X) = boltzmann β K * evolve t K X := by
  unfold evolve
  have hc := boltzmann_comm_exp β t K
  calc
    _ = (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * boltzmann β K) * X *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • K) := by simp only [mul_assoc]
    _ = (boltzmann β K * NormedSpace.exp ((Complex.I * (t : ℂ)) • K)) * X *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • K) := by rw [hc.eq]
    _ = _ := by simp only [mul_assoc]

lemma evolve_mul (t : ℝ) (K X Y : Matrix n n ℂ) :
    evolve t K (X * Y) = evolve t K X * evolve t K Y := by
  unfold evolve
  let Ep := NormedSpace.exp ((Complex.I * (t : ℂ)) • K)
  let En := NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)
  have hi : En * Ep = 1 := by
    dsimp [Ep, En]
    exact exp_time_inverse t K
  calc
    Ep * (X * Y) * En = Ep * (X * (Y * En)) := by simp only [mul_assoc]
    _ = Ep * (X * ((En * Ep) * (Y * En))) := by rw [hi, one_mul]
    _ = (Ep * X * En) * (Ep * Y * En) := by simp only [mul_assoc]

lemma evolve_self (t : ℝ) (K : Matrix n n ℂ) : evolve t K K = K := by
  unfold evolve
  let Ep := NormedSpace.exp ((Complex.I * (t : ℂ)) • K)
  let En := NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)
  have hc : Commute K Ep := by
    dsimp [Ep]
    exact (Commute.refl K).smul_right _ |>.exp_right
  have hi : Ep * En = 1 := by
    dsimp [Ep, En]
    exact exp_time_inverse' t K
  calc
    Ep * K * En = K * Ep * En := by rw [hc.eq.symm]
    _ = K * (Ep * En) := by rw [mul_assoc]
    _ = K := by rw [hi, mul_one]

lemma evolve_sub (t : ℝ) (K X Y : Matrix n n ℂ) :
    evolve t K (X - Y) = evolve t K X - evolve t K Y := by
  unfold evolve
  simp only [sub_mul, mul_sub, mul_assoc]

lemma evolve_lie (t : ℝ) (K X : Matrix n n ℂ) :
    evolve t K ⁅K, X⁆ = ⁅K, evolve t K X⁆ := by
  rw [show ⁅K, X⁆ = K * X - X * K by rfl, evolve_sub, evolve_mul, evolve_mul,
    evolve_self]
  rfl

lemma evolve_commute (t : ℝ) (K X Y : Matrix n n ℂ) (h : Commute X Y) :
    Commute (evolve t K X) (evolve t K Y) := by
  change evolve t K X * evolve t K Y = evolve t K Y * evolve t K X
  rw [← evolve_mul, ← evolve_mul, h.eq]

lemma gibbs_evolve_invariant (β t : ℝ) (K X : Matrix n n ℂ) :
    gibbs β K (evolve t K X) = gibbs β K X := by
  unfold gibbs
  rw [← evolve_boltzmann_mul]
  rw [trace_evolve]

lemma gibbs_evolve_product (β t : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (evolve t K X * Y) = gibbs β K (X * evolve (-t) K Y) := by
  have hxy : evolve t K (X * evolve (-t) K Y) = evolve t K X * Y := by
    rw [evolve_mul]
    rw [← evolve_add, add_neg_cancel, evolve_zero]
  rw [← hxy, gibbs_evolve_invariant]

lemma corr_time_add (β s t : ℝ) (K X Y : Matrix n n ℂ) :
    corr β (s + t) K X Y = corr β s K X (evolve t K Y) := by
  unfold corr
  rw [evolve_add]

lemma corr_time_shift (β s t : ℝ) (K X Y : Matrix n n ℂ) :
    corr β (s + t) K X Y =
      corr β t K (evolve (-s) K X) Y := by
  calc
    corr β (s + t) K X Y = gibbs β K (X * evolve (s + t) K Y) := rfl
    _ = gibbs β K (evolve s K (evolve (-s) K X * evolve t K Y)) := by
      have hsx : evolve s K (evolve (-s) K X) = X := by
        rw [← evolve_add, add_neg_cancel, evolve_zero]
      congr 1
      rw [evolve_mul, hsx, evolve_add]
    _ = gibbs β K (evolve (-s) K X * evolve t K Y) :=
      gibbs_evolve_invariant β s K _
    _ = corr β t K (evolve (-s) K X) Y := rfl

lemma corr_time_zero (β t : ℝ) (K X Y : Matrix n n ℂ) :
    corr β t K X Y = gibbs β K (X * evolve t K Y) := rfl

lemma corr_product_shift (β s t : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (evolve s K X * evolve t K Y) =
      gibbs β K (X * evolve (t - s) K Y) := by
  have hxy : evolve s K (X * evolve (t - s) K Y) =
      evolve s K X * evolve t K Y := by
    rw [evolve_mul, ← evolve_add]
    congr 2
    ring
  rw [← hxy, gibbs_evolve_invariant]

lemma corr_stationary (β s t : ℝ) (K X Y : Matrix n n ℂ) :
    corr β (s + t) K X Y =
      corr β t K (evolve (-s) K X) Y :=
  corr_time_shift β s t K X Y

end Thermal
end Hubbard

module

public import Hubbard.SeamDynamics
public import Hubbard.RealComparison
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-!
# Quasi-local correlations with arbitrary admissible boundary terms

The perturbation of the Hamiltonian may change with the box. The strip
bound has constant one for each self-adjoint perturbed Hamiltonian.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) {n : ℕ} (V : Mat n)

theorem seamAct_compose (z w : ℂ) (X : Mat n) :
    seamAct p V z (seamAct p V w X) = seamAct p V (z+w) X := by
  let K := H p n (box n) + V
  have hz : Commute (z • K) (w • K) := ((Commute.refl _).smul_left z).smul_right w
  rw [seamAct, seamAct, seamAct, add_smul, neg_add_rev, Matrix.exp_add_of_commute _ _ hz,
    Matrix.exp_add_of_commute _ _ hz.symm.neg_left.neg_right]
  simp only [K,mul_assoc]

theorem norm_seamAct_real (hv : IsSeam p V) (t : ℝ) (X : Mat n) :
    ‖seamAct p V (Complex.I*t) X‖ = ‖X‖ := by
  have hK : star (H p n (box n) + V) = H p n (box n) + V := by rw [star_add,H_self,hv.self]
  simpa only [seamAct,Thermal.evolve,neg_mul,neg_smul] using Thermal.norm_evolve_eq _ X hK t

theorem norm_seamGibbs_le (hv : IsSeam p V) (X : Mat n) :
    ‖Thermal.gibbs p.β (H p n (box n) + V) X‖ ≤ ‖X‖ := by
  have hK : star (H p n (box n) + V) = H p n (box n) + V := by rw [star_add,H_self,hv.self]
  exact norm_trace_div_le (Thermal.boltzmann_posDef hK _) _

variable (B X Y : Family)

theorem norm_seamCorrelation_le (n : ℕ) (hb : IsSeam p (B n)) (z : ℂ) :
    ‖seamCorrelation p B X Y n z‖ ≤ ‖Y n‖ * ‖seamAct p (B n) (Complex.I * z) (X n)‖ :=
  (norm_seamGibbs_le p (B n) hb _).trans (norm_mul_le _ _)

theorem seamCorrelation_strip (n : ℕ) (hb : IsSeam p (B n)) :
    KMSStrip p.β
      (fun t => Thermal.gibbs p.β (H p n (box n) + B n)
        (Y n * seamAct p (B n) (Complex.I * t) (X n)))
      (fun t => Thermal.gibbs p.β (H p n (box n) + B n)
        (seamAct p (B n) (Complex.I * t) (X n) * Y n))
      (seamCorrelation p B X Y n) where
  continuous := (differentiable_seamCorrelation p B X Y n).continuous.continuousOn
  holomorphic := (differentiable_seamCorrelation p B X Y n).differentiableOn
  bounded := by
    have h : Continuous (fun s : ℝ => seamAct p (B n) (-(s : ℂ)) (X n)) := by
      let _ : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
      unfold seamAct
      fun_prop
    obtain ⟨M, hm⟩ := isCompact_Icc (a := (0:ℝ)) (b := p.β)
      |>.exists_bound_of_continuousOn h.continuousOn
    refine ⟨‖Y n‖ * M, fun z hz => (norm_seamCorrelation_le p B X Y n hb z).trans ?_⟩
    have he : Complex.I * z = Complex.I * z.re + -(z.im : ℂ) := by
      conv => lhs; rw [← z.re_add_im]
      rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one]
    rw [he, ← seamAct_compose, norm_seamAct_real p _ hb]
    exact mul_le_mul_of_nonneg_left (hm z.im hz) (norm_nonneg _)
  lower _ := rfl
  upper t := by
    have he : Complex.I * (t + p.β * Complex.I) = -(p.β : ℂ) + Complex.I * t := by
      rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
    rw [seamCorrelation,he,← seamAct_compose]
    simpa only [seamAct,Thermal.imaginaryEvolve,neg_smul,neg_neg] using
      (Thermal.gibbs_kms p.β (H p n (box n) + B n)
        (seamAct p (B n) (Complex.I * t) (X n)) (Y n)).symm

theorem norm_seamCorrelation_strip (hβ : 0 < p.β) (n : ℕ) (hb : IsSeam p (B n)) (z : ℂ)
    (hz : z ∈ closedStrip p.β) :
    ‖seamCorrelation p B X Y n z‖ ≤ ‖Y n‖ * ‖X n‖ := by
  refine (seamCorrelation_strip p B X Y n hb).norm_le hβ ?_ ?_ z hz
  · intro t
    refine (norm_seamCorrelation_le p B X Y n hb t).trans ?_
    rw [norm_seamAct_real p _ hb]
  · intro t
    exact (norm_seamGibbs_le p (B n) hb _).trans ((norm_mul_le _ _).trans
      (by rw [norm_seamAct_real p _ hb, mul_comm]))

theorem dist_seamCorrelation_le (A : Family) (hβ : 0 < p.β) (n : ℕ)
    (hb : IsSeam p (B n)) (z : ℂ) (hz : z ∈ closedStrip p.β) :
    dist (seamCorrelation p B X Y n z) (seamCorrelation p B A Y n z) ≤
      ‖Y n‖ * ‖X n - A n‖ := by
  rw [dist_eq_norm]
  simpa only [seamCorrelation,seamAct,Pi.sub_apply,mul_sub,sub_mul,Thermal.gibbs,
    Matrix.trace_sub, sub_div] using norm_seamCorrelation_strip p B (X-A) Y hβ n hb z hz

variable {B X Y}

theorem Quasi.seamCorrelation_uniform (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hs : ∀ᶠ n in atTop, IsSeam p (B n)) {K : Set ℂ} (hk : IsCompact K) (hs' : K ⊆ closedStrip p.β) :
    TendstoUniformlyOn (seamCorrelation p B X Y) (correlation p X Y) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M,hM,hm⟩ := hy.bounded
  obtain ⟨A,ha,h⟩ := hx (ε/6/M) (by positivity)
  have hb := tendstoLocallyUniformly_iff_forall_isCompact.mp (ha.correlation_limit p hy) K hk
  have he := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (ha.seamCorrelation_limit p hy hs) K hk
  filter_upwards [hs,hm,h,Metric.tendstoUniformlyOn_iff.mp hb (ε/6) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp he (ε/6) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp (hx.uniform_correlation p hβ hy hk hs')
      (ε/6) (by positivity)] with n hbnd hmn hn hb' he' hx' z hz
  have h₁ := (dist_boxCorrelation_le p hβ X A Y n z (hs' hz)).trans
    (mul_le_mul hmn hn (norm_nonneg _) hM.le)
  have h₂ := (dist_seamCorrelation_le p B X Y A hβ n hbnd z (hs' hz)).trans
    (mul_le_mul hmn hn (norm_nonneg _) hM.le)
  rw [mul_div_cancel₀ _ hM.ne'] at h₁ h₂
  rw [dist_comm] at h₂
  have h₃ := hb' z hz
  rw [dist_comm] at h₃
  have h₄ := dist_triangle4 (correlation p X Y z) (boxCorrelation p X Y n z)
    (boxCorrelation p A Y n z) (correlation p A Y z)
  refine (dist_triangle4 _ (correlation p A Y z) (seamCorrelation p B A Y n z) _).trans_lt ?_
  linarith [he' z hz,hx' z hz]

end Hubbard.Line

module

public import Hubbard.LineCorrelation

/-!
# Exponential decay on compact time disks

A covariance can be truncated at a cost of at most twice the norm of the
first observable times the truncation error in the second one. For negative
displacements the extra right site in the truncated Hamiltonian is counted
explicitly. Subtracting time zero cancels both one-point terms, without any
assumption about the mean density.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) (q : Channel) (x : ℤ)

theorem norm_cov_le (n : ℕ) (S : Finset ℤ) (X Y : Mat n) :
    ‖cov p n S X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  unfold cov
  have h := norm_mul_le_of_le (norm_expect_le p n S X) (norm_expect_le p n S Y)
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_expect_le p n S (X*Y)).trans (norm_mul_le _ _)) h).trans
      (le_of_eq (by ring)))

theorem cov_sub_right (n : ℕ) (S : Finset ℤ) (X Y Z : Mat n) :
    cov p n S X (Y-Z) = cov p n S X Y - cov p n S X Z := by
  simp only [cov, mul_sub, expect_sub]
  ring

theorem norm_cov_sub_le (n : ℕ) (S : Finset ℤ) (X Y Z : Mat n) :
    ‖cov p n S X Y - cov p n S X Z‖ ≤ 2 * ‖X‖ * ‖Y-Z‖ := by
  rw [← cov_sub_right]
  exact norm_cov_le ..

/-- The integer tail exponent leaves one site for the rightmost bond. -/
def clearance (x : ℤ) := (x.natAbs - 1) / 2

theorem cluster_window {n : ℕ} (hx : x ∈ box n) (z : ℂ) :
    ‖cov p n (box n) (dens n q 0)
      (conj p z n (window x (clearance x)) (dens n q x))‖ ≤
      rate p ^ clearance x * (2 * ‖dens n q 0‖ *
        ‖conj p z n (window x (clearance x)) (dens n q x)‖) := by
  let r := clearance x
  have hm := conj_dens_mem p n q x r z hx
  by_cases h : r = 0
  · rw [show clearance x = 0 from h, pow_zero, one_mul]
    exact norm_cov_le ..
  have hg : 2*r+1 ≤ x.natAbs := by unfold r clearance at *; omega
  by_cases hx' : 0 ≤ x
  · refine cluster p (a := 0) (N := r) (box n)
      (dens_mem q (zero_mem_box n) (by simp)) (supp_mono ?_ hm)
    intro i hi
    simp only [Set.mem_Icc, Set.mem_Ioi] at hi ⊢
    omega
  · refine cluster_rev p (a := -(r:ℤ)) (N := r) (box n)
      (dens_mem q (zero_mem_box n) (by rw [Set.mem_Ioi]; omega)) (supp_mono ?_ hm)
    intro i hi
    simp only [Set.mem_Icc, Set.mem_Iic] at hi ⊢
    omega

theorem density_cov_le {n : ℕ} (hx : x ∈ box n) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ‖cov p n (box n) (dens n q 0) (conj p z n (box n) (dens n q x))‖ ≤
      8 * dynBound p T * decayFactor p ^ clearance x := by
  let r := clearance x
  let X := dens n q 0
  let Y := conj p z n (box n) (dens n q x)
  let Z := conj p z n (window x r) (dens n q x)
  have hp := dynBound_pos p T
  have hd := decayFactor_pos p
  have hX : 2 * ‖X‖ ≤ 4 := by unfold X; linarith [norm_dens n q 0]
  have hY : ‖Y-Z‖ ≤ dynBound p T * decayFactor p ^ r :=
    (conj_dens_sub_le p n q x r hz hx).trans
      (mul_le_mul_of_nonneg_left (quarter_pow_le p r) hp.le)
  have hZ : ‖Z‖ ≤ dynBound p T := conj_dens_le p n q x _ hz hx
  have h₁ := (norm_cov_sub_le p n (box n) X Y Z).trans
    (mul_le_mul hX hY (norm_nonneg _) (by norm_num))
  have h₂ := (cluster_window p q x hx z).trans
    (mul_le_mul (rate_pow_le p r) (mul_le_mul hX hZ (norm_nonneg _) (by norm_num))
      (by positivity) (by positivity))
  exact (norm_le_norm_sub_add _ (cov p n (box n) X Z)).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by unfold r; ring)))

/-- A strictly positive inverse correlation length common to all time disks. -/
def xi := -Real.log (decayFactor p) / 2

theorem xi_pos : 0 < xi p := by
  have := Real.log_neg (decayFactor_pos p) (decayFactor_lt_one p)
  unfold xi
  linarith

theorem clearance_exp_le :
    decayFactor p ^ clearance x ≤
      Real.exp (2 * xi p) * Real.exp (-xi p * |(x:ℝ)|) := by
  have h : x.natAbs ≤ 2 * clearance x + 2 := by unfold clearance; omega
  have h' : |(x : ℝ)| ≤ 2 * (clearance x : ℝ) + 2 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  have he : Real.log (decayFactor p) = -2 * xi p := by unfold xi; ring
  rw [← Real.exp_add]
  calc
    _ = Real.exp ((clearance x : ℝ) * Real.log (decayFactor p)) := by
      rw [Real.exp_nat_mul, Real.exp_log (decayFactor_pos p)]
    _ ≤ _ := by
      rw [Real.exp_le_exp, he]
      linarith [mul_le_mul_of_nonneg_left h' (xi_pos p).le]

theorem cov_cluster_disk {n : ℕ} (hx : x ∈ box n) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ‖cov p n (box n) (dens n q 0) (conj p z n (box n) (dens n q x))‖ ≤
      8 * dynBound p T * Real.exp (2 * xi p) * Real.exp (-xi p * |(x:ℝ)|) := by
  have := dynBound_pos p T
  rw [mul_assoc (8 * _)]
  exact (density_cov_le p q x hx hz).trans
    (mul_le_mul_of_nonneg_left (clearance_exp_le p x) (by positivity))

theorem corr_eq_cov_add {n : ℕ} (hx : x ∈ box n) (t : ℝ) :
    localCorr q p.β p.U p.μ p.h x t n =
      cov p n (box n) (dens n q 0)
        (conj p (Complex.I * t) n (box n) (dens n q x)) +
      expect p n (box n) (dens n q 0) * expect p n (box n) (dens n q x) := by
  have he : expect p n (box n) (conj p (Complex.I * t) n (box n) (dens n q x)) =
      expect p n (box n) (dens n q x) := finite_invariant p t (densityAt q x) n
  rw [localCorr_in_box p q x hx, cov, he, sub_add_cancel]
  rfl

def amplitude (T : ℝ) := 16 * dynBound p T * Real.exp (2 * xi p)

theorem amplitude_pos (T : ℝ) : 0 < amplitude p T := by
  have := dynBound_pos p T
  unfold amplitude
  positivity

theorem finite_cluster (T : ℝ) :
    FiniteVolumeClustering q p.β p.U p.μ p.h T (amplitude p T) (xi p) := by
  refine ⟨⟨amplitude_pos p T, xi_pos p⟩, fun x t ht n => ?_⟩
  by_cases hx : x ∈ box n
  · rw [corr_eq_cov_add p q x hx, corr_eq_cov_add p q x hx, add_sub_add_right_eq_sub]
    have ht' := (imaginary_time_norm t).le.trans ht
    have hz := (imaginary_time_norm 0).le.trans
      ((abs_zero (α := ℝ)).le.trans ((abs_nonneg t).trans ht))
    exact (norm_sub_le _ _).trans
      ((add_le_add (cov_cluster_disk p q x hx ht') (cov_cluster_disk p q x hx hz)).trans
        (le_of_eq (by unfold amplitude; ring)))
  · rw [localCorr_outside p q x hx, localCorr_outside p q x hx, sub_self, norm_zero]
    exact mul_nonneg (amplitude_pos p T).le (Real.exp_pos _).le

theorem finite_windows : FiniteWindowClustering q p.β p.U p.μ p.h :=
  fun T _ => ⟨_, _, finite_cluster p q T⟩

theorem line_cluster (T : ℝ) :
    ExponentialClusteringOn (lineCorr p q) T (amplitude p T) (xi p) := by
  have h := (local_limit p q).toFiniteCorrelationCauchy
  rw [← finiteCorrelationLimit_toFiniteCorrelationCauchy_eq (local_limit p q)]
  exact finiteCorrelationLimit_is_exponentially_clustering h (finite_cluster p q T)

theorem line_windows : WindowClustering (lineCorr p q) :=
  fun T _ => ⟨_, _, line_cluster p q T⟩

/-- The spin or charge profile defined by the actual, convergent second moment. -/
def lineDiffusion := diffusionOfCorrelation (lineCorr p q)

theorem moment_sum (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℝ)^2 * (lineCorr p q x t - lineCorr p q x 0).re)
      (tD (lineDiffusion p q) t) :=
  (line_windows p q).hasSum_diffusionOfCorrelation t

def thermalProfile : InfiniteThermalProfile q p.β p.U p.μ p.h (lineDiffusion p q) where
  zero := diffusionOfCorrelation_zero _
  input := ⟨lineCorr p q, local_limit p q, line_windows p q, moment_sum p q⟩

theorem finiteThermal : FiniteThermalInputs q p.β p.U p.μ p.h (lineDiffusion p q) where
  correlations := (local_limit p q).toFiniteCorrelationCauchy
  zero := diffusionOfCorrelation_zero _
  finite_clustering := finite_windows p q
  moment_sum t := by
    rw [finiteCorrelationLimit_toFiniteCorrelationCauchy_eq (local_limit p q)]
    exact moment_sum p q t

theorem hasProfile : HasProfile q p.β p.U p.μ p.h (lineDiffusion p q) :=
  (thermalProfile p q).hasProfile

theorem profile_iff (D : ℝ → ℝ) :
    HasProfile q p.β p.U p.μ p.h D ↔ D = lineDiffusion p q :=
  ⟨fun h => h.unique (hasProfile p q), fun e => e.symm ▸ hasProfile p q⟩

/-- The channel correspondence now holds for constructed profiles. -/
theorem lineDiffusion_shiba :
    lineDiffusion p .spin = lineDiffusion ⟨p.β, -p.U, p.h, p.μ⟩ .charge :=
  (profile_shiba.mp (hasProfile p .spin)).unique (hasProfile _ .charge)

end Hubbard.Line

namespace Hubbard

theorem exists_unique_profile (q : Channel) (β U μ h : ℝ) :
    ∃! D, HasProfile q β U μ h D :=
  ⟨_, Line.hasProfile ⟨β,U,μ,h⟩ q,
    fun _ hd => hd.unique (Line.hasProfile ⟨β,U,μ,h⟩ q)⟩

end Hubbard

module

public import Hubbard.LineClustering
public import Hubbard.LineCurrentClustering
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Spatial moments before taking the thermodynamic limit

The finite objects here are finite sums of physical Fock matrix elements.
The bound controlling the exchange of limits is independent of the box
and uniform on each bounded real-time interval.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line

variable (p : Model) (q : Channel) (k : ℕ)

def momentTerm (k : ℕ) (C : ℤ → ℝ → ℂ) (t : ℝ) (x : ℤ) :=
  (x:ℝ)^k * (C x t - C x 0).re

def finiteTerm (n : ℕ) :=
  momentTerm k (fun x t => localCorr q p.β p.U p.μ p.h x t n)

def lineTerm := momentTerm k (lineCorr p q)

def finiteMoment (n : ℕ) (t : ℝ) := ∑ x ∈ box n, finiteTerm p q k n t x

def lineMoment (t : ℝ) := ∑' x, lineTerm p q k t x

theorem finiteMoment_sum (n : ℕ) (t : ℝ) :
    HasSum (finiteTerm p q k n t) (finiteMoment p q k n t) := by
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  simp only [finiteTerm, momentTerm, localCorr_outside p q x hx, sub_self, Complex.zero_re,
    mul_zero]

theorem norm_momentTerm_le {C : ℤ → ℝ → ℂ} {x : ℤ} {t A : ℝ}
    (h : ‖C x t - C x 0‖ ≤ A) :
    ‖momentTerm k C t x‖ ≤ |(x:ℝ)|^k * A := by
  rw [momentTerm, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (by positivity)

theorem lineTerm_summable (t : ℝ) : Summable (lineTerm p q k t) := by
  refine ((summable_pow_exp_int k (xi_pos p)).mul_left (amplitude p |t|)).of_norm_bounded ?_
  intro x
  exact (norm_momentTerm_le k ((line_cluster p q |t|).2.2 x t le_rfl)).trans
    (le_of_eq (by ring))

def timeWindow (T : ℝ) := {t : ℝ | |t| ≤ T}

theorem uniform_local_error (x : ℤ) (T : ℝ) :
    Tendsto (fun w : ℕ × ℝ =>
      localCorr q p.β p.U p.μ p.h x w.2 w.1 - lineCorr p q x w.2)
      (atTop ×ˢ 𝓟 (timeWindow T)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (decayFactor_pos p).le
    (decayFactor_lt_one p)).const_mul (32 + 4 * dynBound p T)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (x.natAbs+2*N+1)),
    tendsto_snd.eventually (eventually_mem_set.mpr (mem_principal_self (timeWindow T)))]
    with w hn hw
  rw [dist_zero_right]
  exact (lineCorr_error p q x hw hn).trans_lt hN

theorem uniform_term_error (x : ℤ) (T : ℝ) :
    Tendsto (fun w : ℕ × ℝ => finiteTerm p q k w.1 w.2 x - lineTerm p q k w.2 x)
      (atTop ×ˢ 𝓟 (timeWindow T)) (𝓝 0) := by
  have h₀ : Tendsto (fun w : ℕ × ℝ => localCorr q p.β p.U p.μ p.h x 0 w.1 - lineCorr p q x 0)
      (atTop ×ˢ 𝓟 (timeWindow T)) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (((local_limit p q).tendsto x 0).sub_const (lineCorr p q x 0)).comp
      (tendsto_fst (g := 𝓟 (timeWindow T)))
  have h := (Complex.continuous_re.continuousAt.tendsto.comp
    ((uniform_local_error p q x T).sub h₀)).const_mul ((x:ℝ)^k)
  simp only [sub_self, Complex.zero_re, mul_zero] at h
  refine h.congr fun w => ?_
  simp only [Function.comp_def, finiteTerm, lineTerm, momentTerm, Complex.sub_re]
  ring

/-- Uniform convergence of every integer spatial moment of the density change. -/
theorem finiteMoment_uniform (T : ℝ) :
    TendstoUniformlyOn (finiteMoment p q k) (lineMoment p q k) atTop (timeWindow T) := by
  let f := fun (w : ℕ × ℝ) (x : ℤ) => finiteTerm p q k w.1 w.2 x - lineTerm p q k w.2 x
  have ht : Tendsto (fun w => ∑' x, f w x) (atTop ×ˢ 𝓟 (timeWindow T)) (𝓝 0) := by
    have hb := (summable_pow_exp_int k (xi_pos p)).mul_left (2 * amplitude p T)
    rw [← tsum_zero (β := ℤ) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence (f := f) hb
      (fun x => uniform_term_error p q k x T) ?_
    filter_upwards [tendsto_snd.eventually (eventually_mem_set.mpr
      (mem_principal_self (timeWindow T)))] with w hw x
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_momentTerm_le k ((finite_cluster p q T).bound x w.2 hw w.1))
        (norm_momentTerm_le k ((line_cluster p q T).2.2 x w.2 hw))).trans (le_of_eq (by ring)))
  rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter, Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with w hw
  have h := finiteMoment_sum p q k w.1 w.2
  rw [dist_comm, dist_eq_norm, ← h.tsum_eq, lineMoment,
    ← h.summable.tsum_sub (lineTerm_summable p q k w.2)]
  rwa [dist_zero_right] at hw

theorem finiteMoment_limit (t : ℝ) :
    Tendsto (fun n => finiteMoment p q k n t) atTop (𝓝 (lineMoment p q k t)) :=
  (finiteMoment_uniform p q k |t|).tendsto_at (show t ∈ timeWindow |t| from (le_refl |t|))

theorem secondMoment_eq : lineMoment p q 2 = tD (lineDiffusion p q) :=
  funext fun t => (moment_sum p q t).tsum_eq

theorem secondMoment_uniform (T : ℝ) :
    TendstoUniformlyOn (finiteMoment p q 2) (tD (lineDiffusion p q)) atTop (timeWindow T) :=
  secondMoment_eq p q ▸ finiteMoment_uniform p q 2 T

theorem secondMoment_limit (t : ℝ) :
    Tendsto (fun n => finiteMoment p q 2 n t) atTop (𝓝 (tD (lineDiffusion p q) t)) := by
  rw [← secondMoment_eq]
  exact finiteMoment_limit p q 2 t

end Hubbard.Line

module

public import Hubbard.LineModeContinuity
public import Hubbard.LineMomentLimit
public import Hubbard.LineShibaCurrent
public import Hubbard.LineSusceptibility
public import Hubbard.LineRotationTranspose
public import Hubbard.YangianEdgeSpin

/-!
# Total density correlations and spatial moments on the Hubbard line

Conservation of the zero momentum mode fixes the full complex spatial sum
at each time. The sum is connected for arbitrary fields. Spin reversal or
its Shiba image removes the mean on the appropriate symmetry line.
Transpose symmetry of the finite Gibbs matrices then gives reflection
symmetry of the limiting correlation.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Hubbard.Line
variable (p : Model) (q : Channel)

/-- The complex connected density correlation has total mass χ at every time. -/
theorem densityCov_sum (t : ℝ) :
    HasSum (fun x : ℤ => chainCov p (densityOp q 0) (flow p t (densityOp q x)))
      (susceptibility p q : ℂ) := by
  have ha : densityOp q 0 ∈ lineSpan p := local_mem_span p (densityAt_local q 0)
  have hb := flow_mem_span p t ha
  have h : momentumPair p 0 (densityOp q 0) (flow p t (densityOp q 0)) =
      (susceptibility p q : ℂ) := by
    rw [← inner_vector p 0 ha hb, ← modeFlow_vector]
    change inner ℂ (densityMode p q 0) (modeFlow p 0 t (densityMode p q 0)) = _
    rw [densityMode_conserved, inner_self_eq_norm_sq_to_K, susceptibility_norm_sq,
      Complex.ofReal_pow]
    rfl
  simp only [momentumPair, phase_zero_left, one_mul] at h
  rw [← h]
  refine (summable_pairAt p ha hb).hasSum.congr_fun fun x => ?_
  rw [pairAt, star_densityOp, translate_flow, translate_densityOp, zero_add]

/-- Subtracting the equal-time density profile removes the disconnected
term for every choice of the two fields. -/
theorem lineCorr_change_sum (t : ℝ) :
    HasSum (fun x : ℤ => lineCorr p q x t - lineCorr p q x 0) 0 := by
  have h := (densityCov_sum p q t).sub (densityCov_sum p q 0)
  rw [sub_self] at h
  simpa only [chainCov, state_invariant, sub_sub_sub_cancel_right, lineCorr_op] using h

theorem zerothMoment_eq_zero (t : ℝ) : lineMoment p q 0 t = 0 := by
  simpa only [lineMoment, lineTerm, momentTerm, pow_zero, one_mul,
    Complex.reCLM_apply, Complex.zero_re] using
    (Complex.reCLM.hasSum (lineCorr_change_sum p q t)).tsum_eq

theorem state_charge_zero (hμ : p.μ = 0) (x : ℤ) :
    state p (densityOp .charge x) = 0 := by
  rw [← state_shiba p, shibaEquiv_charge_density]
  exact state_spin_zero p.shiba hμ x

theorem lineCorr_sum_of_zero_mean (h : state p (densityOp q 0) = 0) (t : ℝ) :
    HasSum (fun x : ℤ => lineCorr p q x t) (susceptibility p q : ℂ) := by
  simpa only [chainCov, h, zero_mul, sub_zero, lineCorr_op] using densityCov_sum p q t

theorem spin_lineCorr_sum (hf : p.h = 0) (t : ℝ) :
    HasSum (fun x : ℤ => lineCorr p .spin x t) (susceptibility p .spin : ℂ) :=
  lineCorr_sum_of_zero_mean p .spin (state_spin_zero p hf 0) t

theorem charge_lineCorr_sum (hμ : p.μ = 0) (t : ℝ) :
    HasSum (fun x : ℤ => lineCorr p .charge x t) (susceptibility p .charge : ℂ) :=
  lineCorr_sum_of_zero_mean p .charge (state_charge_zero p hμ 0) t

open TimeReversal

private theorem transpose_evolve_density {L : ℕ} (i : Fin L) (t : ℝ) :
    (Thermal.evolve t (Chain.H L p.U p.μ p.h) (density Fock.annihilator q i))ᵀ =
      Thermal.evolve (-t) (Chain.H L p.U p.μ p.h) (density Fock.annihilator q i) := by
  simp only [Thermal.evolve, Matrix.transpose_mul, ← Matrix.exp_transpose,
    Matrix.transpose_smul, H_transpose, density_transpose, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_neg, mul_assoc]

theorem lineCorr_time_reversal (x : ℤ) (t : ℝ) :
    lineCorr p q x t = star (lineCorr p q x (-t)) := by
  rw [lineCorr_op p q x (-t), ← state_star, star_mul, ← map_star, star_densityOp,
    star_densityOp, densityOp, densityOp, flow_ofQuasi, ← ofQuasi_mul]
  refine tendsto_nhds_unique (((densityAt_local q 0).quasi.mul
    ((densityAt_local q x).quasi.act_real p t)).tendsto p)
    (((((densityAt_local q x).quasi.act_real p (-t)).mul
      (densityAt_local q 0).quasi).tendsto_state p).congr ?_)
  intro n
  rw [finite, finite, expect, expect, H_full, Pi.mul_apply, Pi.mul_apply, act_evolve,
    act_evolve, ← gibbs_transpose p.β p.U p.μ p.h (_ * Thermal.evolve t _ _),
    Matrix.transpose_mul, densityAt, dens, transpose_evolve_density, densityAt, dens,
    density_transpose]

theorem lineCorr_reflection (x : ℤ) (t : ℝ) :
    lineCorr p q (-x) t = lineCorr p q x t :=
  (lineCorr_neg_space p q x t).trans (lineCorr_time_reversal p q x t).symm

theorem lineCorr_re_even (x : ℤ) (t : ℝ) :
    (lineCorr p q x (-t)).re = (lineCorr p q x t).re := by
  rw [← lineCorr_re_neg_space, lineCorr_reflection]

/-- A common summable majorant for all times in a bounded interval. -/
theorem densityCov_moment_bound (k : ℕ) (T : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ x : ℤ, ∀ t : ℝ, |t| ≤ T →
      ‖(x:ℂ)^k * chainCov p (densityOp q 0) (flow p t (densityOp q x))‖ ≤ g x := by
  obtain ⟨A,_,h⟩ := (densityAt_local q 0).cluster_flow p (densityAt_local q 0) T
  refine ⟨_, (summable_pow_exp_int k (xi_pos p)).mul_left A, ?_⟩
  intro x t ht
  rw [norm_mul, norm_pow, Complex.norm_intCast, mul_left_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := h x t ht
  change ‖chainCov p (densityOp q 0) (translate x (flow p t (densityOp q 0)))‖ ≤ _ at he
  rwa [translate_flow, translate_densityOp, zero_add] at he

theorem summable_densityCov_moment (k : ℕ) (t : ℝ) :
    Summable (fun x : ℤ => (x:ℂ)^k * chainCov p (densityOp q 0) (flow p t (densityOp q x))) := by
  obtain ⟨g,hg,h⟩ := densityCov_moment_bound p q k |t|
  exact Summable.of_norm_bounded hg (fun x => h x t le_rfl)

theorem densityCov_reflection (x : ℤ) (t : ℝ) :
    chainCov p (densityOp q 0) (flow p t (densityOp q (-x))) =
      chainCov p (densityOp q 0) (flow p t (densityOp q x)) := by
  have h (i : ℤ) : state p (densityOp q i) = state p (densityOp q 0) := by
    simpa only [translate_densityOp, zero_add] using state_translate p i (densityOp q 0)
  rw [chainCov, chainCov, ← lineCorr_op, ← lineCorr_op, lineCorr_reflection,
    state_invariant, state_invariant, h (-x), h x]

theorem densityCov_odd_moment {k : ℕ} (hk : Odd k) (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℂ)^k * chainCov p (densityOp q 0) (flow p t (densityOp q x))) 0 := by
  have h := (summable_densityCov_moment p q k t).hasSum
  have e := ((Equiv.neg ℤ).hasSum_iff.mpr h).unique
    (h.neg.congr_fun (fun x => by
      simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, hk.neg_pow,
        densityCov_reflection, neg_mul]))
  exact neg_eq_self.mp e.symm ▸ h

theorem first_densityCov_sum (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℂ) * chainCov p (densityOp q 0) (flow p t (densityOp q x))) 0 := by
  simpa only [pow_one] using densityCov_odd_moment p q odd_one t

theorem first_lineCorr_sum (h : state p (densityOp q 0) = 0) (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℂ) * lineCorr p q x t) 0 := by
  simpa only [chainCov, h, zero_mul, sub_zero, lineCorr_op] using first_densityCov_sum p q t

theorem lineMoment_even (k : ℕ) (t : ℝ) :
    lineMoment p q k (-t) = lineMoment p q k t := by
  unfold lineMoment lineTerm momentTerm
  simp only [Complex.sub_re, lineCorr_re_even]

theorem oddMoment_eq_zero {k : ℕ} (hk : Odd k) (t : ℝ) :
    lineMoment p q k t = 0 := by
  have h : HasSum (lineTerm p q k t) (lineMoment p q k t) :=
    (lineTerm_summable p q k t).hasSum
  have e : lineMoment p q k t = -lineMoment p q k t := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr h).unique (h.neg.congr_fun fun x => ?_)
    change lineTerm p q k t (-x) = -lineTerm p q k t x
    simp only [lineTerm, momentTerm, Int.cast_neg, hk.neg_pow, lineCorr_reflection, neg_mul]
  exact neg_eq_self.mp e.symm

theorem firstMoment_eq_zero (t : ℝ) : lineMoment p q 1 t = 0 :=
  oddMoment_eq_zero p q odd_one t

theorem secondMoment_even (t : ℝ) :
    tD (lineDiffusion p q) (-t) = tD (lineDiffusion p q) t := by
  rw [← secondMoment_eq]
  exact lineMoment_even p q 2 t

end Hubbard.Line

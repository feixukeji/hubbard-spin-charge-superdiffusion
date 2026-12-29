module

public import Hubbard.SectorJensenQuasi
public import Hubbard.RingCorrelation

/-!
# Complex-time correlations in the projected Gibbs state

Use the physical Hamiltonian even on the closing bond. The conditioned
functional applies to the complete product, permitting the two local
observables to change sectors individually. The convergence is locally
uniform on the whole complex plane.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Line Thermal

variable {p : Model} {X Y : Family}
  {P : (n : ℕ) → Chain.Space (2*n)}

def ringProduct (p : Model) (X Y : Family) (n : ℕ) (z : ℂ) : Chain.Space (2*n) :=
  let K := ringH p (2*n)
  evenRead (Y n) * (exp ((Complex.I*z) • K) * evenRead (X n) * exp (-((Complex.I*z) • K)))

theorem ringProduct_match (p : Model) (hx : Local X) (hy : Local Y) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, EvenMatches (ringProduct p X Y n z)
      (Y n * seamAct p (evenSeam p n) (Complex.I*z) (X n)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),hx.evenRead_eventually,hy.evenRead_eventually]
    with n hn hxn hyn z
  have he := (ringH_even p hn).smul (Complex.I*z)
  exact hyn.mul ((he.exp.mul hxn).mul he.neg.exp)

def sectorCorrelation (p : Model) (P : (n : ℕ) → Chain.Space (2*n)) (X Y : Family)
    (n : ℕ) (z : ℂ) := conditioned p (P n) (ringProduct p X Y n z)

theorem sectorCorrelation_real (p : Model) (P : (n : ℕ) → Chain.Space (2*n)) (X Y : Family)
    (n : ℕ) (t : ℝ) :
    sectorCorrelation p P X Y n t =
      conditioned p (P n) (evenRead (Y n) * evolve t (ringH p (2*n)) (evenRead (X n))) := by
  simp only [sectorCorrelation,ringProduct,evolve,neg_mul,neg_smul]

theorem differentiable_sectorCorrelation (p : Model) (P : (n : ℕ) → Chain.Space (2*n))
    (X Y : Family) (n : ℕ) : Differentiable ℂ (sectorCorrelation p P X Y n) := by
  let K := ringH p (2*n)
  let tr : Chain.Space (2*n) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap _ ℂ ℂ).comp (LinearMap.mul ℂ _ (boltzmann p.β K)))
  have h : Differentiable ℂ (fun w : ℂ => exp (w • K)) :=
    fun w => (hasDerivAt_exp_smul_const K w).differentiableAt
  have hg : Differentiable ℂ (fun z : ℂ => Complex.I*z) :=
    (differentiable_const Complex.I).mul differentiable_id
  have he : Differentiable ℂ (fun z : ℂ => exp (-((Complex.I * z) • K))) := by
    simpa only [Function.comp_def,Pi.neg_apply,neg_smul] using h.comp hg.neg
  have hc : Differentiable ℂ (ringProduct p X Y n) :=
    (differentiable_const (evenRead (Y n))).mul (((h.comp hg).mul_const _).mul he)
  exact ((tr.differentiable.comp ((differentiable_const (P n)).mul hc)).div_const
    (partition p.β K)).div_const (ringExpect p (P n))

theorem Admissible.correlation_limit (hs : Admissible p P) (hx : Local X) (hy : Local Y) :
    TendstoLocallyUniformly (sectorCorrelation p P X Y) (Line.correlation p X Y) atTop := by
  have hb : ∀ᶠ n : ℕ in atTop, IsSeam p (evenSeam p n) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => evenSeam_isSeam p hn
  refine locally_uniform_of_entire (differentiable_sectorCorrelation p P X Y) ?_ ?_
  · intro T
    obtain ⟨M,hM,hm⟩ := hx.act_bounded p T
    obtain ⟨N,hN,hn⟩ := hy.quasi.bounded
    refine ⟨N*(1+M),by positivity,?_⟩
    filter_upwards [hs.contractive,ringProduct_match p hx hy,hm,hn,
      hx.seamAct_approx p hb T zero_lt_one] with n hC he hmn hnn ha z hz
    have hz' : ‖Complex.I * z‖ ≤ T := by simpa using hz
    have h := hC (ringProduct p X Y n z) 0
    have hz₀ : conditioned p (P n) 0 = 0 := by
      simp only [conditioned,expect,gibbs,mul_zero,Matrix.trace_zero,zero_div]
    rw [hz₀,dist_zero_right,sub_zero,evenMatches_norm_eq (he z)] at h
    refine h.trans ((norm_mul_le _ _).trans (mul_le_mul hnn ?_ (norm_nonneg _) hN.le))
    exact (norm_le_norm_sub_add _ (act p (Complex.I*z) X n)).trans
      (add_le_add (ha _ hz') (hmn _ hz'))
  · intro z
    have h := hs.quasi_limit (A := fun n => ringProduct p X Y n z)
      (hy.quasi.mul (hx.seamAct_quasi p hb (Complex.I*z)))
      ((ringProduct_match p hx hy).mono fun _ hn => hn z)
    rw [ofQuasi_mul hy.quasi (hx.seamAct_quasi p hb _),hx.seamAct_eq p hb,
      ← ofQuasi_mul hy.quasi (hx.act_quasi p _),state_ofQuasi] at h
    exact h

theorem Admissible.real_limit (hs : Admissible p P) (hx : Local X) (hy : Local Y) (t : ℝ) :
    Tendsto (fun n => conditioned p (P n)
      (evenRead (Y n) * evolve t (ringH p (2*n)) (evenRead (X n)))) atTop
      (𝓝 (Line.correlation p X Y t)) := by
  have ht := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (hs.correlation_limit hx hy) {(t : ℂ)} isCompact_singleton
  exact (ht.tendsto_at (Set.mem_singleton (t : ℂ))).congr
    (fun n => sectorCorrelation_real p P X Y n t)

end Hubbard.Sector

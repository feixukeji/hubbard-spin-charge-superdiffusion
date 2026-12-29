module
public import Hubbard.FiniteOrbit
public import Hubbard.GreenKubo
set_option maxHeartbeats 800000
@[expose] public section
noncomputable section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Hubbard

lemma star_flux {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : ι → Spin → A) (x y : ι) (s : Spin) :
    star (flux c x y s) = flux c x y s := by
  simp only [flux, star_smul, star_sub]
  have hscalar : star (-Complex.I / 2) = (Complex.I / 2 : ℂ) := by
    change (starRingEnd ℂ) (-Complex.I / 2) = Complex.I / 2
    rw [map_div₀, map_neg, Complex.conj_I]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      exact map_natCast (starRingEnd ℂ) 2
    rw [h2]
    ring
  rw [hscalar]
  have hxy : star (hop c x y s) = hop c y x s := by
    simp only [hop, star_mul, star_star]
  have hyx : star (hop c y x s) = hop c x y s := by
    simp only [hop, star_mul, star_star]
  rw [hxy, hyx]
  module

lemma star_spinCurrent {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : ι → Spin → A) (x y : ι) : star (spinCurrent c x y) = spinCurrent c x y := by
  simp only [spinCurrent, star_sub, star_flux]

lemma star_chargeCurrent {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (c : ι → Spin → A) (x y : ι) : star (chargeCurrent c x y) = chargeCurrent c x y := by
  simp only [chargeCurrent, star_add, star_flux]

namespace Thermal
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma boltzmann_selfAdjoint {K : Matrix n n ℂ} (hK : star K = K) (β : ℝ) :
    star (boltzmann β K) = boltzmann β K := by
  let B := (-(β : ℂ) / 2) • K
  have hs : star B = B := by
    unfold B
    rw [star_smul, hK]
    have hscalar : star (-(β : ℂ) / 2) = (-(β : ℂ) / 2 : ℂ) := by
      change (starRingEnd ℂ) (-(β : ℂ) / 2) = -(β : ℂ) / 2
      rw [map_div₀, map_neg]
      have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by exact map_natCast (starRingEnd ℂ) 2
      rw [h2]
      have hb : (starRingEnd ℂ) (β : ℂ) = β := by
        change star (β : ℂ) = β
        simp only [Complex.star_def, Complex.conj_ofReal]
      rw [hb]
    rw [hscalar]
  have eq : boltzmann β K = (exp B)ᴴ * exp B := by
    have hh : B + B = (-(β : ℂ)) • K := by
      unfold B
      module
    rw [boltzmann, ← hh, Matrix.exp_add_of_commute B B (Commute.refl _),
      ← Matrix.exp_conjTranspose, ← Matrix.star_eq_conjTranspose, hs]
  rw [eq]
  simp only [star_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma partition_real {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {K : Matrix n n ℂ} (hK : star K = K) (β : ℝ) :
    (partition β K).im = 0 := by
  have hb : star (boltzmann β K) = boltzmann β K := boltzmann_selfAdjoint hK β
  apply (Complex.conj_eq_iff_im).mp
  change star (Matrix.trace (boltzmann β K)) = Matrix.trace (boltzmann β K)
  rw [← Matrix.trace_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using congrArg Matrix.trace hb

lemma partition_re_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {K : Matrix n n ℂ} (hK : star K = K) (β : ℝ) :
    0 < (partition β K).re := by
  have hp : 0 ≤ partition β K :=
    (boltzmann_posDef hK β).posSemidef.trace_nonneg
  have hpne : partition β K ≠ 0 := partition_ne_zero hK β
  have hpp : 0 < partition β K := lt_of_le_of_ne hp (Ne.symm hpne)
  exact (Complex.pos_iff.mp hpp).1
lemma thermalInnerC_corr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (β t : ℝ) (K X Y : Matrix n n ℂ) (hK : star K = K) (hX : star X = X) :
    thermalInnerC β K X (evolve t K Y) =
      partition β K * corr β t K X Y := by
  unfold thermalInnerC corr gibbs
  rw [hX]
  rw [mul_div_cancel₀ _ (partition_ne_zero hK β)]
end Thermal

namespace Chain
open Fock Thermal

theorem hamiltonian_selfAdjoint (L : ℕ) (U μ h : ℝ) : star (H L U μ h) = H L U μ h :=
  (car_chain L).hamiltonian_selfAdjoint Finset.univ (openBonds L) U μ h

theorem star_totalCurrent (L : ℕ) (q : Channel) : star (J L q) = J L q := by
  unfold J
  rw [star_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  cases q <;> simp only [current, star_spinCurrent, star_chargeCurrent]

def gibbsCurrentVector (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    Thermal.GibbsSpace (Finset (Fin L × Spin)) β (H L U μ h)
      (hamiltonian_selfAdjoint L U μ h) :=
  (Thermal.GibbsSpace.valEquiv β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)).symm (J L q)

def gibbsCurrentTrajectory (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    Thermal.GibbsSpace (Finset (Fin L × Spin)) β (H L U μ h)
      (hamiltonian_selfAdjoint L U μ h) :=
  Thermal.gibbsTrajectory β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
    (gibbsCurrentVector L q β U μ h) t

theorem gibbsCurrentTrajectory_val (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    Thermal.GibbsSpace.valEquiv β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
      (gibbsCurrentTrajectory L q β U μ h t) = currentTrajectory L q U μ h t := by
  rw [gibbsCurrentTrajectory, Thermal.gibbsTrajectory, Thermal.gibbsEvolveLinear_apply]
  rfl

theorem gibbsCurrentTrajectory_zero (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    gibbsCurrentTrajectory L q β U μ h 0 = gibbsCurrentVector L q β U μ h := by
  apply (Thermal.GibbsSpace.valEquiv β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)).injective
  rw [gibbsCurrentTrajectory, Thermal.gibbsTrajectory, Thermal.gibbsEvolveLinear_apply]
  simp [gibbsCurrentVector, Thermal.evolve_zero]

theorem gibbsCurrentHilbertCorr (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    inner ℂ (gibbsCurrentVector L q β U μ h) (gibbsCurrentTrajectory L q β U μ h t) =
      Thermal.partition β (H L U μ h) *
        Thermal.corr β t (H L U μ h) (J L q) (J L q) := by
  let K := H L U μ h
  let hK : star K = K := hamiltonian_selfAdjoint L U μ h
  let e := Thermal.GibbsSpace.valEquiv β K hK
  let x := gibbsCurrentVector L q β U μ h
  let y := gibbsCurrentTrajectory L q β U μ h t
  letI : SeminormedAddCommGroup (Matrix (Finset (Fin L × Spin)) (Finset (Fin L × Spin)) ℂ) :=
    Thermal.gibbsSeminormed β K hK
  letI : InnerProductSpace ℂ (Matrix (Finset (Fin L × Spin)) (Finset (Fin L × Spin)) ℂ) :=
    Thermal.gibbsInnerSpace β K hK
  change inner ℂ (e x) (e y) = _
  rw [show e x = J L q by rfl]
  change inner ℂ (J L q) (e (Thermal.gibbsEvolveLinear β K hK t (gibbsCurrentVector L q β U μ h))) = _
  rw [Thermal.gibbsEvolveLinear_apply]
  rw [show e (gibbsCurrentVector L q β U μ h) = J L q by rfl]
  rw [← Thermal.thermalInnerC_eq_inner K hK β]
  rw [Thermal.thermalInnerC_corr β t K (J L q) (J L q) hK (star_totalCurrent L q)]

def gibbsCurrentCorrelation (L : ℕ) (q : Channel) (β U μ h : ℝ) (t : ℝ) : ℝ :=
  correlation (gibbsCurrentTrajectory L q β U μ h) t

theorem gibbsCurrentCorrelation_eq (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    gibbsCurrentCorrelation L q β U μ h t =
      (Thermal.partition β (H L U μ h) *
        Thermal.corr β t (H L U μ h) (J L q) (J L q)).re := by
  unfold gibbsCurrentCorrelation correlation
  rw [gibbsCurrentTrajectory_zero]
  rw [real_inner_eq_re_inner ℂ]
  exact congrArg Complex.re (gibbsCurrentHilbertCorr L q β U μ h t)

theorem gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation (L : ℕ) (q : Channel)
    (β U μ h t : ℝ) :
    gibbsCurrentCorrelation L q β U μ h t =
      (Thermal.partition β (H L U μ h)).re *
        currentCorrelation L q β U μ h t := by
  rw [gibbsCurrentCorrelation_eq]
  simp [Chain.currentCorrelation, Thermal.partition_real
    (hamiltonian_selfAdjoint L U μ h) β, Complex.mul_re]

theorem gibbsCurrentCorrelation_continuous (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    Continuous (gibbsCurrentCorrelation L q β U μ h) := by
  change Continuous (correlation (Thermal.gibbsTrajectory β (H L U μ h)
    (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h)))
  exact Hubbard.Orbit.correlation_continuous
    (Thermal.finiteGibbsOrbit β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
      (gibbsCurrentVector L q β U μ h))

theorem gibbsCurrentCorrelation_even (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    gibbsCurrentCorrelation L q β U μ h (-t) =
      gibbsCurrentCorrelation L q β U μ h t := by
  change correlation (Thermal.gibbsTrajectory β (H L U μ h)
    (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h)) (-t) =
    correlation (Thermal.gibbsTrajectory β (H L U μ h)
      (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h)) t
  exact Hubbard.Orbit.correlation_even
    (Thermal.finiteGibbsOrbit β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
      (gibbsCurrentVector L q β U μ h)) t

theorem currentCorrelation_even (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    currentCorrelation L q β U μ h (-t) = currentCorrelation L q β U μ h t := by
  have hp : 0 < (Thermal.partition β (H L U μ h)).re :=
    Thermal.partition_re_pos (hamiltonian_selfAdjoint L U μ h) β
  have he := gibbsCurrentCorrelation_even L q β U μ h t
  rw [gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation,
      gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation] at he
  exact mul_left_cancel₀ (ne_of_gt hp) he

theorem gibbsCurrentCorrelation_abs_le_zero (L : ℕ) (q : Channel)
    (β U μ h t : ℝ) :
    |gibbsCurrentCorrelation L q β U μ h t| ≤
      gibbsCurrentCorrelation L q β U μ h 0 := by
  let K := H L U μ h
  let hK : star K = K := hamiltonian_selfAdjoint L U μ h
  let x := gibbsCurrentVector L q β U μ h
  let y := gibbsCurrentTrajectory L q β U μ h t
  have hnorm : ‖y‖ = ‖x‖ := by
    change ‖Thermal.gibbsEvolveLinear β K hK t x‖ = ‖x‖
    exact (Thermal.gibbsEvolveIsometry β K hK t).norm_map x
  have habs : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hsq : ‖x‖ * ‖y‖ = inner ℝ x x := by
    rw [hnorm]
    exact (real_inner_self_eq_norm_mul_norm x).symm
  have hbound : |gibbsCurrentCorrelation L q β U μ h t| ≤
      gibbsCurrentCorrelation L q β U μ h 0 := by
    have hleft : gibbsCurrentCorrelation L q β U μ h t = inner ℝ x y := by
      unfold gibbsCurrentCorrelation correlation
      rw [gibbsCurrentTrajectory_zero]
    have hright : gibbsCurrentCorrelation L q β U μ h 0 = inner ℝ x x := by
      unfold gibbsCurrentCorrelation correlation
      rw [gibbsCurrentTrajectory_zero]
    rw [hleft, hright]
    exact habs.trans_eq hsq
  exact hbound

theorem currentCorrelation_abs_le_zero (L : ℕ) (q : Channel)
    (β U μ h t : ℝ) :
    |currentCorrelation L q β U μ h t| ≤ currentCorrelation L q β U μ h 0 := by
  let p : ℝ := (Thermal.partition β (H L U μ h)).re
  have hp : 0 < p := Thermal.partition_re_pos
    (hamiltonian_selfAdjoint L U μ h) β
  have hs := gibbsCurrentCorrelation_abs_le_zero L q β U μ h t
  rw [gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation,
      gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation] at hs
  dsimp [p] at hp ⊢
  rw [abs_mul, abs_of_pos hp] at hs
  exact le_of_mul_le_mul_left (by simpa using hs) hp

def finiteCurrentSecondMoment (L : ℕ) (q : Channel) (β U μ h t : ℝ) : ℝ :=
  ‖integrated (gibbsCurrentTrajectory L q β U μ h) t‖ ^ 2 /
    (Thermal.partition β (H L U μ h)).re

theorem finiteCurrentSecondMoment_nonneg (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    0 ≤ finiteCurrentSecondMoment L q β U μ h t := by
  unfold finiteCurrentSecondMoment
  exact div_nonneg (sq_nonneg _) (le_of_lt
    (Thermal.partition_re_pos (hamiltonian_selfAdjoint L U μ h) β))

theorem finiteCurrentSecondMoment_eq (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    finiteCurrentSecondMoment L q β U μ h t =
      2 * dbl (currentCorrelation L q β U μ h) t := by
  let p : ℝ := (Thermal.partition β (H L U μ h)).re
  have hp : 0 < p := Thermal.partition_re_pos
    (hamiltonian_selfAdjoint L U μ h) β
  have hgreen :=
    Hubbard.Orbit.green_kubo
      (Thermal.finiteGibbsOrbit β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
        (gibbsCurrentVector L q β U μ h)) t
  have hgreen' :
      ‖integrated (gibbsCurrentTrajectory L q β U μ h) t‖ ^ 2 =
        2 * dbl (gibbsCurrentCorrelation L q β U μ h) t := by
    change ‖integrated (Thermal.gibbsTrajectory β (H L U μ h)
        (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h)) t‖ ^ 2 =
      2 * dbl (correlation (Thermal.gibbsTrajectory β (H L U μ h)
        (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h))) t
    exact hgreen
  have hscale : dbl (gibbsCurrentCorrelation L q β U μ h) t =
      p * dbl (currentCorrelation L q β U μ h) t := by
    dsimp [p]
    unfold dbl
    simp_rw [gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation]
    have hfun :
        (fun s : ℝ => s * ((Thermal.partition β (H L U μ h)).re *
          currentCorrelation L q β U μ h s)) =
        (fun s : ℝ => (Thermal.partition β (H L U μ h)).re *
          (s * currentCorrelation L q β U μ h s)) := by
      funext s
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  unfold finiteCurrentSecondMoment
  change ‖integrated (gibbsCurrentTrajectory L q β U μ h) t‖ ^ 2 / p =
    2 * dbl (currentCorrelation L q β U μ h) t
  rw [hgreen', hscale]
  field_simp

theorem finiteCurrentSecondMoment_continuous (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    Continuous (finiteCurrentSecondMoment L q β U μ h) := by
  have hc : Continuous (currentCorrelation L q β U μ h) :=
    continuous_currentCorrelation L q β U μ h
  have hd : Continuous (dbl (currentCorrelation L q β U μ h)) :=
    continuous_dbl hc
  have he : finiteCurrentSecondMoment L q β U μ h =
      fun t => 2 * dbl (currentCorrelation L q β U μ h) t := by
    funext t
    exact finiteCurrentSecondMoment_eq L q β U μ h t
  rw [he]
  exact continuous_const.mul hd

theorem finiteCurrentSecondMoment_shiba (L : ℕ) (β U μ h t : ℝ) :
    finiteCurrentSecondMoment L .spin β U μ h t =
      finiteCurrentSecondMoment L .charge β (-U) h μ t := by
  rw [finiteCurrentSecondMoment_eq, finiteCurrentSecondMoment_eq]
  have hc : (fun s : ℝ => currentCorrelation L .spin β U μ h s) =
      (fun s : ℝ => currentCorrelation L .charge β (-U) h μ s) := by
    funext s
    exact currentCorrelation_shiba L β s U μ h
  change 2 * dbl (fun s : ℝ => currentCorrelation L .spin β U μ h s) t =
    2 * dbl (fun s : ℝ => currentCorrelation L .charge β (-U) h μ s) t
  rw [hc]

theorem currentCorrelation_zero_nonneg (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    0 ≤ currentCorrelation L q β U μ h 0 := by
  have hp : 0 < (Thermal.partition β (H L U μ h)).re :=
    Thermal.partition_re_pos (hamiltonian_selfAdjoint L U μ h) β
  have hinner : 0 ≤
      inner ℝ (gibbsCurrentVector L q β U μ h)
        (gibbsCurrentVector L q β U μ h) := inner_self_nonneg
  have heq := gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation L q β U μ h 0
  have hcorr0 : gibbsCurrentCorrelation L q β U μ h 0 =
      inner ℝ (gibbsCurrentVector L q β U μ h)
        (gibbsCurrentVector L q β U μ h) := by
    unfold gibbsCurrentCorrelation correlation
    rw [gibbsCurrentTrajectory_zero]
  rw [hcorr0] at heq
  have hs : 0 ≤
      (Thermal.partition β (H L U μ h)).re * currentCorrelation L q β U μ h 0 := by
    rw [← heq]
    exact hinner
  exact le_of_mul_le_mul_left (by simpa using hs) hp

theorem currentCorrelation_gram_nonneg {ι : Type*} (L : ℕ) (q : Channel)
    (β U μ h : ℝ) (S : Finset ι) (a s : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, a i * a k *
      currentCorrelation L q β U μ h (s i - s k) := by
  have hp : 0 < (Thermal.partition β (H L U μ h)).re :=
    Thermal.partition_re_pos (hamiltonian_selfAdjoint L U μ h) β
  have hg := Hubbard.Orbit.correlation_gram_nonneg
    (Thermal.finiteGibbsOrbit β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
      (gibbsCurrentVector L q β U μ h)) S a s
  have hprod : 0 ≤ (Thermal.partition β (H L U μ h)).re *
      ∑ i ∈ S, ∑ k ∈ S, a i * a k * currentCorrelation L q β U μ h (s i - s k) := by
    calc
      0 ≤ ∑ i ∈ S, ∑ k ∈ S, a i * a k *
        gibbsCurrentCorrelation L q β U μ h (s i - s k) := hg
      _ = (Thermal.partition β (H L U μ h)).re *
          ∑ i ∈ S, ∑ k ∈ S, a i * a k * currentCorrelation L q β U μ h (s i - s k) := by
        simp_rw [gibbsCurrentCorrelation_eq_partition_mul_currentCorrelation]
        have hterm : ∀ i k, a i * a k * ((Thermal.partition β (H L U μ h)).re *
            currentCorrelation L q β U μ h (s i - s k)) =
            (Thermal.partition β (H L U μ h)).re *
              (a i * a k * currentCorrelation L q β U μ h (s i - s k)) := by
          intro i k
          ring
        simp_rw [hterm]
        rw [show (∑ i ∈ S, ∑ k ∈ S,
            (Thermal.partition β (H L U μ h)).re *
              (a i * a k * currentCorrelation L q β U μ h (s i - s k))) =
            (Thermal.partition β (H L U μ h)).re *
              ∑ i ∈ S, ∑ k ∈ S, a i * a k * currentCorrelation L q β U μ h (s i - s k) by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]]
  exact le_of_mul_le_mul_left (by simpa using hprod) hp

theorem gibbsCurrentGreenKubo (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    tD (diffusion (gibbsCurrentTrajectory L q β U μ h)) t =
      2 * dbl (gibbsCurrentCorrelation L q β U μ h) t := by
  change tD (diffusion (Thermal.gibbsTrajectory β (H L U μ h)
      (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h))) t =
    2 * dbl (correlation (Thermal.gibbsTrajectory β (H L U μ h)
      (hamiltonian_selfAdjoint L U μ h) (gibbsCurrentVector L q β U μ h))) t
  exact Hubbard.Orbit.green_kubo_diffusion
    (Thermal.finiteGibbsOrbit β (H L U μ h) (hamiltonian_selfAdjoint L U μ h)
      (gibbsCurrentVector L q β U μ h)) t

end Chain
end Hubbard







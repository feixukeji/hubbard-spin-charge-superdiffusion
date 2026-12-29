module

public import Hubbard.LineState
public import Hubbard.InfiniteThermal

/-!
# Open-box correlations and their thermodynamic limit

The density at the origin and the density at x evolve in the actual
open-chain Hamiltonian. A window of N interaction terms on either side of
x is enough for an exponentially accurate approximation on a fixed time
disk. An additional N sites control the Gibbs boundary effect.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (q : Channel) (x : ℤ)

/-- A single-site density, in integer coordinates. -/
def densityAt : Family := fun n => dens n q x

theorem densityAt_local : Local (densityAt q x) := local_dens x q

theorem densityAt_localAt {r : ℕ} (hx : x.natAbs ≤ r) : LocalAt r (densityAt q x) := by
  have h := box_mono hx (mem_box_natAbs x)
  exact ⟨fun n hn => dens_mem q (box_mono hn h) h,
    fun _ hn _ hm => same_dens hm (box_mono hn h) q⟩

/-- Line correlation in physical time, with the same operator order as in (1.2). -/
def lineCorr (t : ℝ) : ℂ :=
  omega p (densityAt q 0 * act p (Complex.I * t) (densityAt q x))

theorem lineCorr_state (t : ℝ) :
    lineCorr p q x t = state p (ofQuasi (densityAt_local q 0).quasi *
      ofQuasi ((densityAt_local q x).quasi.act_real p t)) := by
  rw [← ofQuasi_mul, state_ofQuasi]
  rfl

theorem zero_mem_box (n : ℕ) : (0 : ℤ) ∈ box n := by rw [mem_box]; omega

theorem localCorr_in_box {n : ℕ} (hx : x ∈ box n) (t : ℝ) :
    localCorr q p.β p.U p.μ p.h x t n =
      finite p (densityAt q 0 * act p (Complex.I * t) (densityAt q x)) n := by
  have hz : site n 0 = ⟨n, by omega⟩ := by
    exact Fin.ext (by rw [site, dite_eq_left (mem_box.mp (zero_mem_box n))]; simp)
  rw [localCorr, dite_eq_left (mem_box.mp hx), finite, expect, Pi.mul_apply,
    act_evolve, H_full, densityAt, densityAt, dens, dens, hz, site,
    dite_eq_left (mem_box.mp hx)]
  rfl

theorem localCorr_outside {n : ℕ} (hx : x ∉ box n) (t : ℝ) :
    localCorr q p.β p.U p.μ p.h x t n = 0 := by
  rw [localCorr, dite_eq_right (mt mem_box.mpr hx)]

/-- No Cauchy, state-existence or clustering hypothesis. -/
theorem local_limit :
    LocalCorrelationLimit q p.β p.U p.μ p.h (lineCorr p q) := by
  refine ⟨fun x t => ?_⟩
  have h := ((densityAt_local q 0).quasi.mul ((densityAt_local q x).quasi.act_real p t)).tendsto p
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  exact (localCorr_in_box p q x (box_mono hn (mem_box_natAbs _)) t).symm

theorem norm_localCorr_le (t : ℝ) (n : ℕ) :
    ‖localCorr q p.β p.U p.μ p.h x t n‖ ≤ 4 := by
  by_cases hx : x ∈ box n
  · rw [localCorr_in_box p q x hx]
    refine (norm_expect_le p n (box n) _).trans ?_
    rw [Pi.mul_apply]
    exact (norm_mul_le_of_le (norm_dens n q 0)
      ((norm_act_real p t (densityAt q x) n).le.trans (norm_dens n q x))).trans (by norm_num)
  · rw [localCorr_outside p q x hx, norm_zero]
    norm_num

theorem norm_lineCorr_le (t : ℝ) : ‖lineCorr p q x t‖ ≤ 4 :=
  le_of_tendsto ((local_limit p q).tendsto x t).norm
    (Eventually.of_forall (norm_localCorr_le p q x t))

def localBoundWitness : FiniteVolumeLocalBound q p.β p.U p.μ p.h where
  bound _ _ := 4
  nonneg _ _ := by norm_num
  bound_corr _ _ x t n _ _ := norm_localCorr_le p q x t n

/-- One decay factor simultaneously controls the thermal and dynamical errors. -/
def decayFactor := max (rate p) (1/4 : ℝ)

theorem decayFactor_pos : 0 < decayFactor p :=
  lt_of_lt_of_le (rate_pos p) (le_max_left ..)

theorem decayFactor_lt_one : decayFactor p < 1 :=
  max_lt (rate_lt_one p) (by norm_num)

theorem rate_pow_le (N : ℕ) : rate p ^ N ≤ decayFactor p ^ N :=
  pow_le_pow_left₀ (rate_pos p).le (le_max_left ..) _

theorem quarter_pow_le (N : ℕ) : (1/4 : ℝ) ^ N ≤ decayFactor p ^ N :=
  pow_le_pow_left₀ (by norm_num) (le_max_right ..) _

/-- Local approximation to the product in the dynamical density correlation. -/
def productWindow (t : ℝ) (N : ℕ) : Family :=
  densityAt q 0 * (fun n => conj p (Complex.I * t) n (window x N) (dens n q x))

theorem productWindow_localAt (t : ℝ) (N : ℕ) :
    LocalAt (x.natAbs+N+1) (productWindow p q x t N) := by
  have h : LocalAt (x.natAbs+N+1) (fun n => H p n (window x N)) := by
    apply localAt_H_of_mem
    intro i hi
    rw [window, Finset.mem_Icc] at hi
    simp only [mem_box]
    omega
  have hz := h.smul (Complex.I * (t:ℂ))
  exact (densityAt_localAt q 0 (by omega)).mul
    ((hz.exp.mul (densityAt_localAt q x (by omega))).mul hz.neg.exp)

theorem productWindow_norm (t : ℝ) (N n : ℕ) :
    ‖productWindow p q x t N n‖ ≤ 4 := by
  have hc := norm_conj_real p n (window x N) t (dens n q x) (H_self p _ _)
  exact (norm_mul_le_of_le (norm_dens n q 0) (hc.le.trans (norm_dens n q x))).trans (by norm_num)

theorem imaginary_time_norm (t : ℝ) : ‖Complex.I * (t:ℂ)‖ = |t| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem productWindow_error {t T : ℝ} (ht : |t| ≤ T) (N n : ℕ) (hx : x ∈ box n) :
    ‖localCorr q p.β p.U p.μ p.h x t n - finite p (productWindow p q x t N) n‖ ≤
      2 * (dynBound p T * decayFactor p ^ N) := by
  rw [localCorr_in_box p q x hx]
  refine (norm_expect_sub_le p n (box n) _ _).trans ?_
  simp only [productWindow, Pi.mul_apply, ← mul_sub]
  exact norm_mul_le_of_le (norm_dens n q 0)
    ((conj_dens_sub_le p n q x N ((imaginary_time_norm t).le.trans ht) hx).trans
      (mul_le_mul_of_nonneg_left (quarter_pow_le p N) (dynBound_pos p T).le))

theorem corr_compare {t T : ℝ} (ht : |t| ≤ T) {N n m : ℕ}
    (hn : x.natAbs+2*N+1 ≤ n) (hm : n ≤ m) :
    dist (localCorr q p.β p.U p.μ p.h x t n) (localCorr q p.β p.U p.μ p.h x t m) ≤
      (32 + 4 * dynBound p T) * decayFactor p ^ N := by
  let X := productWindow p q x t N
  have h₁ := productWindow_error p q x ht N n (box_mono (by omega) (mem_box_natAbs x))
  have h₂ := productWindow_error p q x ht N m (box_mono (by omega) (mem_box_natAbs x))
  have h₃ : ‖finite p X n - finite p X m‖ ≤ 32 * decayFactor p ^ N := by
    refine ((productWindow_localAt p q x t N).compare p (N := N) (by omega) hm).trans ?_
    exact mul_le_mul (by linarith [productWindow_norm p q x t N (x.natAbs+N+1)])
      (rate_pow_le p N) (pow_nonneg (rate_pos p).le N) (by norm_num)
  rw [norm_sub_rev] at h₂
  apply (dist_triangle4 _ (finite p X n) (finite p X m) _).trans
  simp only [dist_eq_norm]
  exact (add_le_add (add_le_add h₁ h₃) h₂).trans (le_of_eq (by ring))

/-- Actual finite-volume boundary witness for arbitrary model parameters. -/
def boundary : BoundaryDecayInput q p.β p.U p.μ p.h where
  B T := 32 + 4 * dynBound p T
  ρ := decayFactor p
  B_nonneg T _ := by have := dynBound_pos p T; positivity
  ρ_nonneg := (decayFactor_pos p).le
  ρ_lt_one := decayFactor_lt_one p
  bound x t T N n m ht hn := by
    rcases le_total n m with h | h
    · exact corr_compare p q x ht (le_of_le_min_left hn) h
    · rw [dist_comm]
      exact corr_compare p q x ht (le_of_le_min_right hn) h

theorem boundary_limit_eq : (boundary p q).limit = lineCorr p q :=
  (boundary p q).local_limit.unique (local_limit p q)

theorem lineCorr_error {t T : ℝ} (ht : |t| ≤ T) {n N : ℕ}
    (hn : x.natAbs+2*N+1 ≤ n) :
    ‖localCorr q p.β p.U p.μ p.h x t n - lineCorr p q x t‖ ≤
      (32 + 4 * dynBound p T) * decayFactor p ^ N := by
  refine le_of_tendsto (tendsto_const_nhds.sub ((local_limit p q).tendsto x t)).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (dist_eq_norm ..).symm.le.trans (corr_compare p q x ht hn hm)

end Hubbard.Line

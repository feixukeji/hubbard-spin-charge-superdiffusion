module

public import Hubbard.LineFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Entire orbits and the microscopic generator

A commutator with an extensive Hamiltonian stabilises on a local family.
In particular its support stays finite. Equicontinuity for the orbit of
this commutator gives a uniform first order remainder estimate in each
large box. Passing that estimate to the completion differentiates the
actual infinite-volume orbit in operator norm.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) {X Y : Family} {m n : ℕ}

/-- The pointwise Hamiltonian commutator. The factor `I` for physical time
is inserted in `Local.hasDerivAt_flow` below. -/
def delta (X : Family) : Family :=
  fun n => H p n (box n) * X n - X n * H p n (box n)

theorem LocalAt.delta_eq (hx : LocalAt m X) (hn : m+1 ≤ n) :
    delta p X n = H p n (box (m+1)) * X n - X n * H p n (box (m+1)) := by
  simp only [delta, H, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (box_mono hn)
  intro i hi hi'
  rw [mem_box] at hi'
  apply sub_eq_zero.mpr
  exact (term_comm _ _ _ (by rw [Finset.mem_coe, mem_box]; omega)
    (by rw [Finset.mem_coe, mem_box]; omega) (hx.mem n (by omega))).eq

theorem LocalAt.delta_local (hx : LocalAt m X) : LocalAt (m+2) (delta p X) := by
  have hh := localAt_H p (m+1)
  have hc := (hh.mul (hx.mono (by omega))).sub ((hx.mono (by omega)).mul hh)
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hx.delta_eq p (by omega : m+1 ≤ k)]
    exact hc.mem k hk
  · intro k hk l hl
    rw [hx.delta_eq p (by omega : m+1 ≤ k), hx.delta_eq p (by omega : m+1 ≤ l)]
    exact hc.same k hk l hl

theorem Local.delta_local (hx : Local X) : Local (delta p X) := by
  obtain ⟨m, hm⟩ := hx
  exact ⟨m+2, hm.delta_local p⟩

/-- The Hamiltonian terms touching a fixed support suffice for the
generator in the completed algebra. -/
theorem LocalAt.ofQuasi_delta (hx : LocalAt m X) :
    ofQuasi (Local.delta_local p (X := X) ⟨m, hx⟩).quasi =
      ofQuasi (local_H p (box (m+1))).quasi * ofQuasi (Local.quasi (X := X) ⟨m, hx⟩) -
      ofQuasi (Local.quasi (X := X) ⟨m, hx⟩) * ofQuasi (local_H p (box (m+1))).quasi := by
  rw [← ofQuasi_mul, ← ofQuasi_mul, ← ofQuasi_sub]
  exact ofQuasi_congr _ _ ((eventually_ge_atTop (m+1)).mono fun _ hn => hx.delta_eq p hn)

/-- Finite-box derivative for a complex exponent parameter. -/
theorem hasDerivAt_act (X : Family) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun z => act p z X n) (act p w (delta p X) n) w := by
  let K := H p n (box n)
  have hp := hasDerivAt_exp_smul_const (𝕂 := ℂ) K w
  have hm := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-K) w
  have h := (hp.mul_const (X n)).mul hm
  simp only [smul_neg] at h
  have hc : Commute (exp (-(w • K))) K :=
    ((Commute.refl K).smul_left w).neg_left.exp_left
  refine h.congr_deriv ?_
  change _ = exp (w • K) * (K * X n - X n * K) * exp (-(w • K))
  rw [mul_neg, hc.eq, mul_neg, ← sub_eq_add_neg]
  simp only [mul_sub, sub_mul, mul_assoc]

/-- Entire orbit in the exponent parameter. -/
def expOrbit (hx : Local X) (z : ℂ) : ChainAlg := ofQuasi (hx.act_quasi p z)

/-- Entire orbit in physical time, so real arguments are exactly `flow`. -/
def localOrbit (hx : Local X) (z : ℂ) : ChainAlg := expOrbit p hx (Complex.I * z)

theorem localOrbit_real (hx : Local X) (t : ℝ) :
    localOrbit p hx t = flow p t (ofQuasi hx.quasi) :=
  (flow_ofQuasi p t hx.quasi).symm

theorem flow_localOrbit (hx : Local X) (t : ℝ) (z : ℂ) :
    flow p t (localOrbit p hx z) = localOrbit p hx (t+z) := by
  unfold localOrbit expOrbit
  rw [flow_ofQuasi]
  apply ofQuasi_congr
  filter_upwards with n
  rw [act_compose, mul_add]

@[simp] theorem localOrbit_zero (hx : Local X) : localOrbit p hx 0 = ofQuasi hx.quasi := by
  simpa only [Complex.ofReal_zero, flow_zero] using localOrbit_real p hx 0

/-- The finite-volume first order remainder in a ball is controlled by the
oscillation of the derivative in that same ball. -/
private theorem remainder_le (X : Family) (n : ℕ) (w z : ℂ) {r ε : ℝ}
    (hw : w ∈ Metric.ball w r) (hz : z ∈ Metric.ball w r)
    (h : ∀ u ∈ Metric.ball w r, ‖act p u (delta p X) n - act p w (delta p X) n‖ ≤ ε) :
    ‖act p z X n - act p w X n - (z-w) • act p w (delta p X) n‖ ≤ ε * ‖z-w‖ := by
  let A := act p w (delta p X) n
  let f (u : ℂ) := act p u X n - (u-w) • A
  have hd (u : ℂ) : HasDerivAt f (act p u (delta p X) n - A) u := by
    simpa only [f, one_smul] using! (hasDerivAt_act p X n u).sub
      (((hasDerivAt_id' u).sub_const w).smul_const A)
  have hv := (convex_ball w r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) h hw hz
  simpa only [f, A, sub_self, zero_smul, sub_zero, sub_right_comm (act p z X n)] using hv

theorem Local.hasDerivAt_expOrbit (hx : Local X) (w : ℂ) :
    HasDerivAt (expOrbit p hx) (expOrbit p (hx.delta_local p) w) w := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (hx.delta_local p).act_continuous_tail p w hε
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hN
  filter_upwards [Metric.ball_mem_nhds w hr] with z hz
  unfold expOrbit
  rw [← ofQuasi_sub, ← ofQuasi_smul, ← ofQuasi_sub]
  apply le_of_tendsto (Quasi.tendsto_norm_ofQuasi _)
  filter_upwards [eventually_ge_atTop N] with k hk
  exact remainder_le p X k w z (Metric.mem_ball_self hr) hz fun u hu => h hu k hk

theorem Local.hasDerivAt_localOrbit (hx : Local X) (w : ℂ) :
    HasDerivAt (localOrbit p hx) (Complex.I • localOrbit p (hx.delta_local p) w) w := by
  have h : HasDerivAt (fun z : ℂ => Complex.I * z) Complex.I w := by
    simpa using (hasDerivAt_id' w).const_mul Complex.I
  exact (hx.hasDerivAt_expOrbit p (Complex.I * w)).scomp w h

theorem Local.entire_localOrbit (hx : Local X) : Differentiable ℂ (localOrbit p hx) :=
  fun z => (hx.hasDerivAt_localOrbit p z).differentiableAt

/-- Physical-time generator of the strongly continuous group, on its dense
domain of local observables. -/
theorem Local.hasDerivAt_flow (hx : Local X) (t : ℝ) :
    HasDerivAt (fun u => flow p u (ofQuasi hx.quasi))
      (Complex.I • flow p t (ofQuasi (hx.delta_local p).quasi)) t := by
  have h := (hx.hasDerivAt_localOrbit p t).scomp t Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
    localOrbit_real] using h

end Hubbard.Line

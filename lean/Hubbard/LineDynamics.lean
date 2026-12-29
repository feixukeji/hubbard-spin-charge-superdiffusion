module

public import Hubbard.LineWindow
public import Hubbard.LineSupport
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex and real dynamics in the infinite Hubbard chain

At fixed support radius the complex-time truncations are coherent local
families and converge uniformly on each compact time disk in operator norm
on a full tail of boxes. The real-time maps are isometries, so the strong
continuity established on local families extends to all quasi-local ones.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

open CARTrace ExpLocality

variable (p : Model)

theorem act_evolve (t : ℝ) (X : Family) (n : ℕ) :
    act p (Complex.I * (t : ℂ)) X n =
      Thermal.evolve t (Chain.H (2*n+1) p.U p.μ p.h) (X n) := by
  rw [act, conj_evolve, H_full]

theorem act_imaginaryEvolve (u : ℝ) (X : Family) (n : ℕ) :
    act p (-(u : ℂ)) X n =
      Thermal.imaginaryEvolve u (Chain.H (2*n+1) p.U p.μ p.h) (X n) := by
  rw [act, conj_imaginaryEvolve, H_full]

theorem norm_act_real (t : ℝ) (X : Family) (n : ℕ) :
    ‖act p (Complex.I * (t : ℂ)) X n‖ = ‖X n‖ :=
  norm_conj_real p n (box n) t _ (H_self p _ _)

theorem norm_act_real_sub (t : ℝ) (X Y : Family) (n : ℕ) :
    ‖act p (Complex.I * (t : ℂ)) X n - act p (Complex.I * (t : ℂ)) Y n‖ = ‖X n - Y n‖ := by
  simpa only [act_sub, Pi.sub_apply] using norm_act_real p t (X-Y) n

theorem star_act (z : ℂ) (X : Family) :
    star (act p z X) = act p (-star z) (star X) := by
  funext n
  exact star_conj p z n (box n) _ (H_self p _ _)

theorem H_inter_box (n : ℕ) (S : Finset ℤ) : H p n (S ∩ box n) = H p n S := by
  apply Finset.sum_subset (Finset.inter_subset_left ..)
  intro i hi hi'
  have hn : i ∉ box n := fun h => hi' (Finset.mem_inter.mpr ⟨hi, h⟩)
  rw [term, ite_eq_right hn]

theorem conj_inter_box (z : ℂ) (n : ℕ) (S : Finset ℤ) (X : Mat n) :
    conj p z n (S ∩ box n) X = conj p z n S X := by
  simp only [conj, H_inter_box]

/-- The complex-scaled Hamiltonian remains a sum of the same local terms. -/
def scaled (n : ℕ) (z : ℂ) (i : ℤ) : Mat n := z • term n p.U p.μ p.h i

theorem sum_scaled (n : ℕ) (z : ℂ) (S : Finset ℤ) :
    (∑ i ∈ S, scaled p n z i) = z • H p n S := by
  rw [H, Finset.smul_sum]
  rfl

theorem scaled_le (n : ℕ) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) (i : ℤ) :
    ‖scaled p n z i‖ ≤ T * strength p.U p.μ p.h := by
  rw [scaled, norm_smul]
  exact mul_le_mul hz (norm_term n _ _ _ i) (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem scaled_far (n : ℕ) (z : ℂ) (i j : ℤ) (hij : 1 < |i-j|) :
    Commute (scaled p n z i) (scaled p n z j) :=
  ((term_far p n i j hij).smul_left _).smul_right _

theorem scaled_near {n : ℕ} (z : ℂ) {X : Mat n} {x : ℤ} {m : ℕ}
    (hx : X ∈ supp n (window x m : Set ℤ)) : Near (scaled p n z) x m X := by
  intro i hi
  apply Commute.smul_left
  refine term_comm _ _ _ ?_ ?_ hx
  · rw [Finset.mem_coe, mem_window]
    omega
  · rw [Finset.mem_coe, mem_window]
    have ht := abs_sub_le i (i+1) x
    rw [show i-(i+1) = -1 by ring, abs_neg, abs_one] at ht
    omega

theorem scaled_near_dens (n : ℕ) (z : ℂ) (q : Channel) (x : ℤ) (hx : x ∈ box n) :
    Near (scaled p n z) x 0 (dens n q x) :=
  scaled_near p z (dens_mem q hx (by simp [mem_window]))

/-- Finite-volume bound valid for all subcollections of interaction terms. -/
theorem conj_dens_le (n : ℕ) (q : Channel) (x : ℤ) (S : Finset ℤ) {z : ℂ} {T : ℝ}
    (hz : ‖z‖ ≤ T) (hx : x ∈ box n) :
    ‖conj p z n S (dens n q x)‖ ≤ dynBound p T := by
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnear : ∀ i, 1 < |i-x| → Commute (scaled p n z i) (dens n q x) := by
    simpa [Near] using scaled_near_dens p n z q x hx
  have h := conjugate_le S hh (scaled_le p n hz) (scaled_far p n z) hnear
  rw [sum_scaled] at h
  rw [dynBound, mul_comm (2 : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (norm_dens n q x) (bound_pos _).le)

theorem window_agrees (n : ℕ) (x : ℤ) (r : ℕ) (i : ℤ) (hi : |i-x| < (r : ℤ)) :
    i ∈ box n ↔ i ∈ window x r ∩ box n := by
  rw [Finset.mem_inter, and_iff_right (mem_window.mpr hi.le)]

/-- Exponentially small truncation error, also when the requested window
crosses the boundary of the finite box. -/
theorem conj_dens_sub_le (n : ℕ) (q : Channel) (x : ℤ) (r : ℕ) {z : ℂ} {T : ℝ}
    (hz : ‖z‖ ≤ T) (hx : x ∈ box n) :
    ‖conj p z n (box n) (dens n q x) - conj p z n (window x r) (dens n q x)‖ ≤
      dynBound p T * (1/4 : ℝ)^r := by
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnear : ∀ i, 1 < |i-x| → Commute (scaled p n z i) (dens n q x) := by
    simpa [Near] using scaled_near_dens p n z q x hx
  have h := conjugate_sub_le _ _ r hh (scaled_le p n hz) (scaled_far p n z) hnear
    (window_agrees n x r)
  simp only [sum_scaled] at h
  rw [← conj_inter_box p z n (window x r), dynBound, mul_comm (2 : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_dens n q x) (bound_pos _).le) (by positivity))

theorem conj_dens_mem (n : ℕ) (q : Channel) (x : ℤ) (r : ℕ) (z : ℂ) (hx : x ∈ box n) :
    conj p z n (window x r) (dens n q x) ∈ supp n (Set.Icc (x - (r:ℤ)) (x+r+1)) := by
  let I := Set.Icc (x - (r:ℤ)) (x+r+1)
  have hX : dens n q x ∈ supp n I := dens_mem q hx (by rw [Set.mem_Icc]; omega)
  have hH : H p n (window x r) ∈ supp n I := by
    apply H_mem
    intro i hi
    rw [window, Finset.mem_Icc] at hi
    simp only [I, Set.mem_Icc]
    omega
  have hZ := (supp n I).smul_mem hH z
  exact mul_mem (mul_mem (supp_exp hZ) hX) (supp_exp (neg_mem hZ))

variable {m n : ℕ} {X Y : Family}

/-- A finite collection of interactions acts coherently as soon as all of its
anchors and right neighbours fit in the same fixed box. -/
theorem localAt_H_of_mem {S : Finset ℤ}
    (hs : ∀ i ∈ S, i ∈ box m ∧ i+1 ∈ box m) :
    LocalAt m (fun n => H p n S) := by
  refine ⟨fun _ _ => H_mem p hs, ?_⟩
  intro k hk l hl
  apply Matches.sum
  intro i hi
  exact same_term hl (box_mono hk (hs i hi).1) (box_mono hk (hs i hi).2) _ _ _

theorem localAt_H (r : ℕ) : LocalAt (r+1) (fun n => H p n (box r)) := by
  apply localAt_H_of_mem
  simp only [mem_box]
  intros
  omega

theorem local_H (S : Finset ℤ) : Local (fun n => H p n S) := by
  refine ⟨S.sup Int.natAbs + 1, localAt_H_of_mem p ?_⟩
  intro i hi
  have h := Finset.le_sup (f := Int.natAbs) hi
  simp only [mem_box]
  omega

theorem LocalAt.neg (hx : LocalAt m X) : LocalAt m (-X) := by
  simpa using hx.smul (-1)

theorem LocalAt.sub (hx : LocalAt m X) (hy : LocalAt m Y) : LocalAt m (X-Y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem LocalAt.conj_box (z : ℂ) (hx : LocalAt m X) (r : ℕ) :
    LocalAt (m+r+1) (fun n => conj p z n (box (m+r)) (X n)) := by
  have h := (localAt_H p (m+r)).smul z
  exact (h.exp.mul (hx.mono (by omega))).mul h.neg.exp

theorem Local.conj (z : ℂ) (hx : Local X) (S : Finset ℤ) :
    Local (fun n => Line.conj p z n S (X n)) := by
  have h := (local_H p S).smul z
  exact (h.exp.mul hx).mul h.neg.exp

/-- Majorant for an observable in the box of radius `m`, on a time disk
of radius `T`. It has no dependence on the outer box radius `n`. -/
def localBound (m : ℕ) (X : Family) (T : ℝ) : ℝ :=
  4 * majorant (4 * (T * strength p.U p.μ p.h)) m (2*4) * ‖X m‖

theorem localBound_nonneg (m : ℕ) (X : Family) (T : ℝ) : 0 ≤ localBound p m X T :=
  mul_nonneg (mul_nonneg (by norm_num) (majorant_pos _ _ _).le) (norm_nonneg _)

theorem LocalAt.act_le (hx : LocalAt m X) (hn : m ≤ n) {z : ℂ} {T : ℝ}
    (hz : ‖z‖ ≤ T) : ‖act p z X n‖ ≤ localBound p m X T := by
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hx.mem n hn)
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have h := two_sided_norm_le (u := 4) (box n) hh (scaled_le p n hz) (scaled_far p n z)
    h0 h0 hnz hnz hnear (by norm_num)
  rw [localBound, hx.norm_eq le_rfl hn]
  simpa only [act, conj, sum_scaled, add_zero] using h

theorem LocalAt.act_sub_le (hx : LocalAt m X) (r : ℕ) (hn : m ≤ n) {z : ℂ} {T : ℝ}
    (hz : ‖z‖ ≤ T) :
    ‖act p z X n - conj p z n (box (m+r)) (X n)‖ ≤ localBound p m X T * (1/4 : ℝ)^r := by
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hx.mem n hn)
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have h := two_sided_sub_le (u := 4) _ _ r hh (scaled_le p n hz) (scaled_far p n z)
    h0 h0 hnz hnz hnear (by norm_num) (window_agrees n 0 (m+r))
  rw [localBound, hx.norm_eq le_rfl hn, ← conj_inter_box p z n (box (m+r))]
  simpa only [act, conj, sum_scaled, window_zero_left, add_zero, one_div] using h

theorem Local.act_bounded (hx : Local X) (T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ T → ‖act p z X n‖ ≤ B := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨localBound p m X T + 1, add_pos_of_nonneg_of_pos (localBound_nonneg ..) zero_lt_one,
    ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn z hz
  exact (hm.act_le p hn hz).trans (le_add_of_nonneg_right zero_le_one)

theorem LocalAt.act_approx (hx : LocalAt m X) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ n, m ≤ n → ∀ z : ℂ, ‖z‖ ≤ T →
      ‖act p z X n - conj p z n (box (m+r)) (X n)‖ ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)).const_mul (localBound p m X T)
  rw [mul_zero] at ht
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨r, fun n hn z hz => (hx.act_sub_le p r hn hz).trans hr.le⟩

/-- Every local observable has a quasi-local image at every complex time. -/
theorem Local.act_quasi (z : ℂ) (hx : Local X) : Quasi (act p z X) := by
  obtain ⟨m, hm⟩ := hx
  intro ε hε
  obtain ⟨r, hr⟩ := hm.act_approx p ‖z‖ hε
  exact ⟨_, ⟨_, hm.conj_box p z r⟩, (eventually_ge_atTop m).mono fun n hn => hr n hn z le_rfl⟩

/-- Real evolution preserves the whole quasi-local algebra. -/
theorem Quasi.act_real (t : ℝ) (hx : Quasi X) : Quasi (act p (Complex.I * (t : ℂ)) X) := by
  intro ε hε
  obtain ⟨Y, hy, h⟩ := hx (ε/2) (by positivity)
  obtain ⟨Z, hz, k⟩ := hy.act_quasi p (Complex.I * (t : ℂ)) (ε/2) (by positivity)
  refine ⟨Z, hz, ?_⟩
  filter_upwards [h, k] with n hn kn
  apply (norm_sub_le_norm_sub_add_norm_sub _ (act p (Complex.I * t) Y n) _).trans
  rw [norm_act_real_sub]
  exact (add_le_add hn kn).trans (by linarith)

/-- Continuity of the entire local orbit, uniformly in the outer box. The
single cutoff is chosen on a disk strictly containing the base time. -/
theorem Local.act_continuous_tail (hx : Local X) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ z : ℂ in 𝓝 w, ∀ n, N ≤ n → ‖act p z X n - act p w X n‖ ≤ ε := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨r, hr⟩ := hm.act_approx p (‖w‖+1) (show 0 < ε/3 by positivity)
  let N := m+r+1
  let F (z : ℂ) (n : ℕ) := Line.conj p z n (box (m+r)) (X n)
  have hf (z : ℂ) : LocalAt N (F z) := hm.conj_box p z r
  have ht : Tendsto (fun z => F z N) (𝓝 w) (𝓝 (F w N)) :=
    (continuous_conj p N (box (m+r)) (X N)).continuousAt
  have hw : ‖w‖ < ‖w‖ + 1 := by linarith
  refine ⟨N, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw),
    ht.eventually (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))] with z hz hz' n hn
  have hmn : m ≤ n := (show m ≤ N by unfold N; omega).trans hn
  have h₁ : ‖act p z X n - F z n‖ ≤ ε/3 := hr n hmn z hz.le
  have h₂ : ‖F z n - F w n‖ ≤ ε/3 := by
    have he := ((hf z).sub (hf w)).norm_eq le_rfl hn
    simp only [Pi.sub_apply] at he
    rw [← he, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hz').le
  have h₃ : ‖F w n - act p w X n‖ ≤ ε/3 := by
    rw [norm_sub_rev]
    exact hr n hmn w hw.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F z n) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (F w n) _).trans
    (add_le_add h₂ h₃))).trans ?_
  linarith

/-- A single time neighbourhood works simultaneously in every sufficiently
large volume for a quasi-local representative at any real base time. -/
theorem Quasi.act_continuous_tail (hx : Quasi X) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ t : ℝ in 𝓝 s, ∀ n, N ≤ n →
      ‖act p (Complex.I * t) X n - act p (Complex.I * s) X n‖ ≤ ε := by
  obtain ⟨Y, hy, h⟩ := hx (ε/3) (by positivity)
  obtain ⟨M, hm⟩ := eventually_atTop.mp h
  obtain ⟨R, hr⟩ := hy.act_continuous_tail p (Complex.I * s) (show 0 < ε/3 by positivity)
  have hc : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  refine ⟨max M R, ?_⟩
  filter_upwards [hc.continuousAt.eventually hr] with t ht n hn
  obtain ⟨hM, hR⟩ := max_le_iff.mp hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (act p (Complex.I * t) Y n) _).trans ?_
  rw [norm_act_real_sub]
  have h₃ : ‖act p (Complex.I * s) Y n - act p (Complex.I * s) X n‖ ≤ ε/3 := by
    rw [norm_act_real_sub, norm_sub_rev]
    exact hm n hM
  refine (add_le_add (hm n hM) ((norm_sub_le_norm_sub_add_norm_sub _
    (act p (Complex.I * s) Y n) _).trans (add_le_add (ht n hR) h₃))).trans ?_
  linarith

end Hubbard.Line

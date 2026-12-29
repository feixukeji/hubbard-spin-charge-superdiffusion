module

public import Hubbard.LineShiftLimit
public import Hubbard.LineState

/-!
# Translation of complex-time dynamics

Windows with any fixed centre converge in the operator norm of the infinite
chain. Combining this with the exact translation of finite windows gives
translation invariance for two arbitrary local insertions and all complex times.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open ExpLocality

variable (p : Model) {X Y X' Y' : Family} {a : ℤ} {m n r N : ℕ}

/-- The truncation window can be centred at any site, independently of the
chosen bound on the support of the local observable. -/
theorem LocalAt.act_sub_window (hx : LocalAt m X) (x : ℤ) (hn : m ≤ n)
    (hr : m + N + x.natAbs ≤ r) (z : ℂ) :
    ‖act p z X n - conj p z n (window x r) (X n)‖ ≤
      localBound p m X ‖z‖ * (1/4 : ℝ)^N := by
  have hh := mul_nonneg (norm_nonneg z) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hx.mem n hn)
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have he (i : ℤ) (hi : |i-0| < ((m+N : ℕ) : ℤ)) :
      i ∈ box n ↔ i ∈ window x r ∩ box n := by
    rw [abs_lt] at hi
    rw [Finset.mem_inter, and_iff_right]
    rw [window, Finset.mem_Icc]
    omega
  have h := two_sided_sub_le (u := 4) _ _ N hh (scaled_le p n le_rfl) (scaled_far p n z)
    h0 h0 hnz hnz hnear (by norm_num) he
  rw [localBound, hx.norm_eq le_rfl hn, ← conj_inter_box p z n (window x r)]
  simpa only [act, conj, sum_scaled, add_zero, one_div] using h

theorem tendsto_ofQuasi_window (z : ℂ) (x : ℤ) (hx : Local X) :
    Tendsto (fun r : ℕ => ofQuasi (hx.conj p z (window x r)).quasi) atTop
      (𝓝 (ofQuasi (hx.act_quasi p z))) := by
  obtain ⟨k, hk⟩ := show Local X from hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)).const_mul (localBound p k X ‖z‖)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (k+N+x.natAbs)] with r hr
  rw [dist_comm, dist_eq_norm, ← ofQuasi_sub]
  refine lt_of_le_of_lt ?_ hN
  refine le_of_tendsto ((hx.act_quasi p z).sub
    (hx.conj p z (window x r)).quasi).tendsto_norm_ofQuasi ?_
  exact (eventually_ge_atTop k).mono fun _ hn => hk.act_sub_window p x hn hr z

theorem tendsto_omega_mul_window (z : ℂ) (x : ℤ) (hx : Local X) (hy : Quasi Y) :
    Tendsto (fun r : ℕ => omega p (Y * (fun n => conj p z n (window x r) (X n)))) atTop
      (𝓝 (omega p (Y * act p z X))) := by
  have ht := (state p).continuous.continuousAt.tendsto.comp
    ((tendsto_ofQuasi_window p z x hx).const_mul (ofQuasi hy))
  simp only [Function.comp_def, ← ofQuasi_mul, state_ofQuasi] at ht
  exact ht

theorem Translates.omega_mul_act_eq (h : Translates a X X') (h' : Translates a Y Y')
    (hx : Local X) (hx' : Local X') (hy : Local Y) (hy' : Local Y') (z : ℂ) :
    omega p (Y * act p z X) = omega p (Y' * act p z X') := by
  refine tendsto_nhds_unique (tendsto_omega_mul_window p z 0 hx hy.quasi)
    ((tendsto_omega_mul_window p z (0+a) hx' hy'.quasi).congr ?_)
  intro r
  exact ((h'.mul (h.conj_window p z 0 r)).omega_eq p
    (hy.mul (hx.conj p z _)) (hy'.mul (hx'.conj p z _))).symm

theorem Translates.correlation_eq (h : Translates a X X') (h' : Translates a Y Y')
    (hx : Local X) (hx' : Local X') (hy : Local Y) (hy' : Local Y') (z : ℂ) :
    correlation p X Y z = correlation p X' Y' z :=
  h.omega_mul_act_eq p h' hx hx' hy hy' (Complex.I * z)

theorem omega_dens_mul_act_add (q q' : Channel) (x y : ℤ) (z : ℂ) (a : ℤ) :
    omega p ((fun n => dens n q (x+a)) * act p z (fun n => dens n q' (y+a))) =
    omega p ((fun n => dens n q x) * act p z (fun n => dens n q' y)) :=
  ((Translates.dens a y q').omega_mul_act_eq p (Translates.dens a x q)
    (local_dens _ _) (local_dens _ _) (local_dens _ _) (local_dens _ _) z).symm

theorem omega_dens_mul_act_sub (q q' : Channel) (x y : ℤ) (z : ℂ) :
    omega p ((fun n => dens n q x) * act p z (fun n => dens n q' y)) =
    omega p ((fun n => dens n q 0) * act p z (fun n => dens n q' (y-x))) := by
  simpa only [zero_add, sub_add_cancel] using omega_dens_mul_act_add p q q' 0 (y-x) z x

end Hubbard.Line

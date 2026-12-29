module

public import Hubbard.LineKMS
public import Hubbard.LineState
import Mathlib.Tactic.Linarith

/-!
# Stability under arbitrary exhaustion of the interaction anchors

The matrix at stage n acts on [-n,n]. A retained index i contributes its
on-site term and, if present in the box, its bond to i+1. Outside each
eventually complete central interval no monotonicity or connectivity is
required. Neither the Gibbs state nor the dynamics depends on this choice.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace ExpLocality

/-- Every fixed finite set of interaction anchors is eventually present. -/
def Exhausts (S : ℕ → Finset ℤ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, box k ⊆ S n

theorem exhausts_box : Exhausts box :=
  fun k => (eventually_ge_atTop k).mono fun _ hn => box_mono hn

theorem exhausts_interval {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hr : Tendsto r atTop atTop) :
    Exhausts (fun n => Finset.Icc (-(l n : ℤ)) (r n : ℤ)) := by
  intro k
  filter_upwards [hl.eventually (eventually_ge_atTop k),
    hr.eventually (eventually_ge_atTop k)] with n hn hm i hi
  simp only [mem_box, Finset.mem_Icc] at hi ⊢
  omega

variable (p : Model) {X Y : Family} {S : ℕ → Finset ℤ} {n m r : ℕ} {D : Finset ℤ}

theorem LocalAt.compare_selection (hx : LocalAt m X) (hn : m+r ≤ n)
    (hd : box (m+r) ⊆ D) :
    ‖expect p n D (X n) - finite p X n‖ ≤ 4 * ‖X m‖ * rate p ^ r := by
  have hm : m ≤ n := by omega
  rw [hx.norm_eq le_rfl hm]
  refine compare_inside p (l := -(m:ℤ)) (r := m) (by omega)
    (supp_mono (fun _ hi => mem_box.mp hi) (hx.mem n hm)) ?_
  intro i hi hi'
  have h : i ∈ box (m+r) := by rw [mem_box]; omega
  exact iff_of_true (hd h) (box_mono hn h)

theorem LocalAt.selection_error (hx : LocalAt m X) (hn : m+r ≤ n)
    (hd : box (m+r) ⊆ D) :
    ‖expect p n D (X n) - omega p X‖ ≤ 12 * ‖X m‖ * rate p ^ r := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ (finite p X n) _).trans
    ((add_le_add (hx.compare_selection p hn hd) (hx.error p hn)).trans (le_of_eq (by ring)))

/-- The same limit on all quasi-local representatives, in the full sequence. -/
theorem Quasi.exhaustion_limit (hx : Quasi X) (hs : Exhausts S) :
    Tendsto (fun n => expect p n (S n) (X n)) atTop (𝓝 (state p (ofQuasi hx))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y,⟨m,hy⟩,ha⟩ := hx (ε/4) (by positivity)
  have ht := (rate_tendsto p).const_mul (4 * ‖Y m‖)
  rw [mul_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  filter_upwards [ha, hs (m+r), eventually_ge_atTop (m+r),
    Metric.tendsto_nhds.mp (hx.tendsto_state p) (ε/4) (by positivity)] with n hn hd hmn hlim
  have h₁ := (norm_expect_sub_le p n (S n) (X n) (Y n)).trans hn
  have h₂ : ‖expect p n (S n) (Y n) - finite p Y n‖ < ε/4 :=
    (hy.compare_selection p hmn hd).trans_lt hr
  have h₃ : ‖finite p Y n - finite p X n‖ ≤ ε/4 := by
    rw [norm_sub_rev]
    exact (norm_expect_sub_le p n (box n) _ _).trans hn
  refine (dist_triangle _ (finite p X n) _).trans_lt ?_
  apply lt_of_le_of_lt (add_le_add_left (dist_triangle4 _ (expect p n (S n) (Y n))
    (finite p Y n) _) _)
  simp only [dist_eq_norm] at hlim ⊢
  linarith

theorem LocalAt.selected_le (hx : LocalAt m X) (hn : m ≤ n) (D : Finset ℤ)
    {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) : ‖conj p z n D (X n)‖ ≤ localBound p m X T := by
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hx.mem n hn)
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have h := two_sided_norm_le (u := 4) D hh (scaled_le p n hz) (scaled_far p n z)
    h0 h0 hnz hnz hnear (by norm_num)
  rw [localBound, hx.norm_eq le_rfl hn]
  simpa only [conj, sum_scaled, add_zero] using h

theorem LocalAt.selected_sub_le (hx : LocalAt m X) (hn : m+r ≤ n)
    (hd : box (m+r) ⊆ D) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ‖conj p z n D (X n) - act p z X n‖ ≤ localBound p m X T * (1/4 : ℝ)^r := by
  have hm : m ≤ n := by omega
  have hh := mul_nonneg ((norm_nonneg _).trans hz) (strength_nonneg p.U p.μ p.h)
  have hnz : Near (scaled p n z) 0 0 0 := fun _ _ => Commute.zero_right _
  have hnear : Near (scaled p n z) 0 m (X n) :=
    scaled_near p z (by rw [window_zero_left]; exact hx.mem n hm)
  have h0 := (norm_zero (E := Mat n)).le.trans hh
  have h := two_sided_sub_le (u := 4) D (box n) r hh (scaled_le p n hz) (scaled_far p n z)
    h0 h0 hnz hnz hnear (by norm_num) (fun i hi => by
      have hi' : i ∈ box (m+r) := by rw [← window_zero_left,mem_window]; exact hi.le
      exact iff_of_true (hd hi') (box_mono hn hi'))
  rw [localBound, hx.norm_eq le_rfl hm]
  simpa only [act, conj, sum_scaled, add_zero, one_div] using h

theorem Local.exhaustion_dynamics (hx : Local X) (hs : Exhausts S)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ T → ‖Line.conj p z n (S n) (X n) - act p z X n‖ < ε := by
  obtain ⟨m,hm⟩ := hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)).const_mul (localBound p m X T)
  rw [mul_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hs (m+r), eventually_ge_atTop (m+r)] with n hd hn z hz
  exact (hm.selected_sub_le p hn hd hz).trans_lt hr

theorem Quasi.exhaustion_real (hx : Quasi X) (hs : Exhausts S)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖conj p (Complex.I * t) n (S n) (X n) - act p (Complex.I * t) X n‖ < ε := by
  obtain ⟨Y,hy,ha⟩ := hx (ε/3) (by positivity)
  filter_upwards [ha,hy.exhaustion_dynamics p hs T (show 0 < ε/3 by positivity)]
    with n hn hd t ht
  have hd' := hd (Complex.I * t) (by simpa using ht)
  have h' := norm_act_real_sub p t X Y n
  rw [norm_sub_rev] at h'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (conj p (Complex.I * t) n (S n) (Y n)) _).trans_lt ?_
  rw [← conj_sub, norm_conj_real p n (S n) _ _ (H_self p _ _)]
  apply lt_of_le_of_lt (add_le_add_right
    (norm_sub_le_norm_sub_add_norm_sub _ (act p (Complex.I * t) Y n) _) _)
  linarith

end Hubbard.Line

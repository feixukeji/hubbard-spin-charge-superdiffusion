module

public import Hubbard.FoldedChain
public import Hubbard.LineState

/-!
# Exponential comparison of periodic and open Gibbs expectations

Deleting a complete shell separates a central observable from the seam.
The normalized traces of the two cut Hamiltonians then agree exactly.
The two-copy residual estimate controls the uncut difference with a
constant which depends only on the thermodynamic parameters.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Hubbard.Line
open Fock CARTrace ExpLocality

variable (p : Model) {n r N : ℕ} {B X : Mat n} {S : Finset ℤ} {k : ℤ}

def seamBound := bound (5 * thermalStrength p)

theorem one_le_seamBound : 1 ≤ seamBound p :=
  one_le_bound _ (mul_nonneg (by norm_num) (thermalStrength_nonneg p))

def seamRate := Cut.rho (2 * seamBound p ^ 2)

theorem seamRate_pos : 0 < seamRate p :=
  Cut.rho_pos (Cut.replica_constant (one_le_seamBound p))

theorem seamRate_lt_one : seamRate p < 1 :=
  Cut.rho_lt_one (Cut.replica_constant (one_le_seamBound p))

theorem seamRate_tendsto :
    Tendsto (fun N : ℕ => seamRate p ^ N) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (seamRate_pos p).le (seamRate_lt_one p)

def layer (B : Mat n) (j : ℤ) : Mat n := (-(p.β:ℂ)) • folded p B j

def foldedW (B : Mat n) (S : Finset ℤ) : Mat n := exp (∑ j ∈ S, layer p B j)

theorem layer_self (hb : IsSeam p B) (j : ℤ) : star (layer p B j) = layer p B j := by
  simp [layer, star_smul, folded_self p hb]

theorem foldedW_pos (hb : IsSeam p B) (S : Finset ℤ) : (foldedW p B S).PosDef := by
  apply exp_posDef
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => layer_self p hb j

theorem foldedW_full (hn : 0 < n) (B : Mat n) :
    foldedW p B (Finset.Icc (0:ℤ) n) = Thermal.boltzmann p.β (H p n (box n) + B) := by
  rw [foldedW, Thermal.boltzmann, ← folded_sum p hn, Finset.smul_sum]
  rfl

theorem foldedW_estimates (hb : IsSeam p B) (S : Finset ℤ) (a : ℤ) (N : ℕ) :
    Cut.Estimates (fun D => foldedW p B (cutSet S a D)) N (seamBound p) := by
  apply cut_estimates (h := layer p B) S a N
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (thermalStrength_nonneg p))
  · intro i
    rw [layer, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (folded_norm p hb i) (abs_nonneg _)).trans ?_
    exact le_of_eq (by unfold thermalStrength; ring)
  · exact fun i j h => ((folded_comm p hb h).smul_left _).smul_right _
  · exact layer_self p hb

def innerSites (k : ℤ) : Set ℤ := {x | (x.natAbs:ℤ) ≤ k}

theorem layers_inner (hb : IsSeam p B) (S : Finset ℤ) (k : ℤ) :
    (∑ i ∈ before S k, layer p B i) ∈ supp n (innerSites k) := by
  apply sum_mem
  intro i hi
  have := (Finset.mem_filter.mp hi).2
  refine (supp n _).smul_mem (supp_mono ?_ (folded_supported p hb i).mem) _
  intro x hx
  simp only [shell, innerSites, Set.mem_ofPred_eq] at hx ⊢
  omega

theorem shell_outside (hk : k ∉ S) (i : ℤ) (hi : i ∈ after S k) :
    Disjoint (shell i) (innerSites k) := by
  obtain ⟨him, hil⟩ := Finset.mem_filter.mp hi
  have : i ≠ k := fun he => hk (he ▸ him)
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  simp only [shell, innerSites, Set.mem_ofPred_eq] at hx hx'
  omega

theorem layers_outer (hb : IsSeam p B) (hk : k ∉ S) :
    (∑ i ∈ after S k, layer p B i) ∈ supp n (innerSites k)ᶜ := by
  apply sum_mem
  intro i hi
  refine (supp n _).smul_mem (supp_mono ?_ (folded_supported p hb i).mem) _
  exact fun _ hx => Set.disjoint_left.mp (shell_outside hk i hi) hx

theorem layers_comm (hb : IsSeam p B) (hk : k ∉ S) (hx : X ∈ supp n (innerSites k)) :
    Commute (∑ i ∈ after S k, layer p B i) X := by
  apply Commute.sum_left
  exact fun i hi => ((folded_supported p hb i).comm (shell_outside hk i hi) hx).smul_left _

theorem foldedW_split (hb : IsSeam p B) (hk : k ∉ S) :
    foldedW p B S = foldedW p B (before S k) * foldedW p B (after S k) := by
  unfold foldedW
  rw [← Finset.sum_filter_add_sum_filter_not S (· < k)]
  exact Matrix.exp_add_of_commute _ _ (layers_comm p hb hk (layers_inner p hb S k)).symm

/-- Exact CAR factorization after a single paired deletion. -/
theorem folded_ratio (hb : IsSeam p B) (hk : k ∉ S) (hx : X ∈ supp n (innerSites k)) :
    (foldedW p B S * X).trace / (foldedW p B S).trace =
      (foldedW p B (before S k) * X).trace / (foldedW p B (before S k)).trace := by
  have hne := (foldedW_pos p hb S).trace_pos.ne'
  rw [foldedW_split p hb hk] at hne ⊢
  have hd : Disjoint {i : Fin (2*n+1) | pos i ∈ innerSites k}
      {i | pos i ∈ (innerSites k)ᶜ} := Set.disjoint_left.mpr fun _ hi hj => hj hi
  exact trace_ratio_left (car_chain _) hd
    (supp_exp (layers_inner p hb S k)) (supp_exp (layers_outer p hb hk))
    hx (layers_comm p hb hk hx).exp_left hne

theorem folded_ratio_eq (hb : IsSeam p B) (hk : k ∉ S) (hkn : k ≤ (n:ℤ)-1)
    (hx : X ∈ supp n (innerSites k)) :
    (foldedW p B S * X).trace / (foldedW p B S).trace =
      (foldedW p (0 : Mat n) S * X).trace / (foldedW p (0 : Mat n) S).trace := by
  have he : foldedW p B (before S k) = foldedW p (0 : Mat n) (before S k) := by
    refine congrArg exp (Finset.sum_congr rfl fun i hi => ?_)
    have hlt : i < k := (Finset.mem_filter.mp hi).2
    rw [layer, layer, folded_eq_zeroSeam p B (hlt.trans_le hkn)]
  rw [folded_ratio p hb hk hx, folded_ratio p (zero_isSeam p n) hk hx, he]

/-- Radius-independent estimate in operator norm. The observable may be odd. -/
theorem seam_compare (hb : IsSeam p B) (hx : X ∈ supp n (box r : Set ℤ))
    (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (H p n (box n) + B) X - expect p n (box n) X‖ ≤
      seamRate p ^ N * (‖X‖ + ‖X‖) := by
  let S := Finset.Icc (0:ℤ) n
  have h := (foldedW_estimates p hb S r N).compare
    (foldedW_estimates p (zero_isSeam p n) S r N) (one_le_seamBound p) X X (by
      intro D hd hne
      obtain ⟨k, hl, hr, hk⟩ := separating_cut r hd hne
      refine folded_ratio_eq p hb (hk S) (by omega) (supp_mono ?_ hx)
      intro i hi
      have := mem_box.mp hi
      change (i.natAbs:ℤ) ≤ k
      omega)
  simp only [S, cutSet_empty, foldedW_full p (show 0 < n by omega), add_zero] at h
  exact h

/-- An explicit error estimate relative to the infinite-volume state. -/
theorem LocalAt.seam_error {Y : Family} (hy : LocalAt r Y)
    (hb : IsSeam p B) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (H p n (box n) + B) (Y n) - omega p Y‖ ≤
      2 * ‖Y r‖ * seamRate p ^ N + 8 * ‖Y r‖ * rate p ^ N := by
  have h := seam_compare p hb (hy.mem n (by omega)) hn
  rw [← hy.norm_eq le_rfl (show r ≤ n by omega), ← two_mul, mul_comm (seamRate p ^ N)] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (finite p Y n) _).trans
    (add_le_add h (hy.error p (by omega)))

theorem seam_norm_sub (hb : IsSeam p B) (X Y : Mat n) :
    ‖Thermal.gibbs p.β (H p n (box n) + B) X -
      Thermal.gibbs p.β (H p n (box n) + B) Y‖ ≤ ‖X-Y‖ := by
  have hK : star (H p n (box n) + B) = H p n (box n) + B := by
    rw [star_add, H_self, hb.self]
  simp only [Thermal.gibbs, ← sub_div, ← Matrix.trace_sub, ← mul_sub]
  exact norm_trace_div_le (Thermal.boltzmann_posDef hK _) _

/-- Convergence along the whole sequence, allowing a different seam at each size. -/
theorem Quasi.seam_tendsto {Y Z : Family} (hy : Quasi Y)
    (hZ : ∀ᶠ n in atTop, IsSeam p (Z n)) :
    Tendsto (fun n => Thermal.gibbs p.β (H p n (box n) + Z n) (Y n)) atTop
      (𝓝 (state p (ofQuasi hy))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, ⟨b, hu⟩, hu'⟩ := hy (ε/4) (by positivity)
  have ht := (seamRate_tendsto p).mul_const (‖U b‖ + ‖U b‖)
  rw [zero_mul] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hY := (Metric.tendsto_nhds.mp (hy.tendsto_state p)) (ε/4) (by positivity)
  filter_upwards [hZ, hu', hY, eventually_ge_atTop (b+N+1)] with m hm hU hY' hmn
  let g := Thermal.gibbs p.β (H p m (box m) + Z m)
  have h₁ : dist (g (Y m)) (g (U m)) ≤ ε/4 := by
    rw [dist_eq_norm]
    exact (seam_norm_sub p hm _ _).trans hU
  have h₂ : dist (g (U m)) (finite p U m) < ε/4 := by
    rw [dist_eq_norm]
    apply (seam_compare p hm (hu.mem m (by omega)) hmn).trans_lt
    rw [← hu.norm_eq le_rfl (show b ≤ m by omega)]
    exact hN
  have h₃ : dist (finite p U m) (finite p Y m) ≤ ε/4 := by
    rw [dist_comm, dist_eq_norm]
    exact (norm_expect_sub_le p _ _ _ _).trans hU
  have h₄ := dist_triangle4 (g (Y m)) (g (U m)) (finite p U m) (finite p Y m)
  exact (dist_triangle (g (Y m)) (finite p Y m) _).trans_lt (by linarith)

theorem Quasi.oddRing_tendsto {Y : Family} (hy : Quasi Y) :
    Tendsto (fun n => Thermal.gibbs p.β (H p n (box n) + oddSeam n) (Y n)) atTop
      (𝓝 (state p (ofQuasi hy))) :=
  hy.seam_tendsto p (Eventually.of_forall (oddSeam_isSeam p))

theorem Quasi.evenRing_tendsto {Y : Family} (hy : Quasi Y) :
    Tendsto (fun n => Thermal.gibbs p.β (H p n (box n) + evenSeam p n) (Y n)) atTop
      (𝓝 (state p (ofQuasi hy))) :=
  hy.seam_tendsto p ((eventually_gt_atTop 0).mono fun _ hn => evenSeam_isSeam p hn)

end Hubbard.Line
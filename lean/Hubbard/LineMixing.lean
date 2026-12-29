module

public import Hubbard.LineSupport
public import Hubbard.ReplicaGibbs

/-!
# Exponential clustering and boundary stability for the open Hubbard chain

The constants below depend on the four thermodynamic parameters only.
One missing interaction separates arbitrary CAR observables, including odd
ones. We keep all integer coordinates, also for cuts outside the box.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard.Line
open Fock CARTrace ExpLocality

variable (p : Model)

def thermalStrength := |p.β| * strength p.U p.μ p.h

theorem thermalStrength_nonneg : 0 ≤ thermalStrength p :=
  mul_nonneg (abs_nonneg _) (strength_nonneg ..)

def cutBound := bound (thermalStrength p)

theorem one_le_cutBound : 1 ≤ cutBound p :=
  one_le_bound _ (thermalStrength_nonneg p)

/-- Decay factor per intervening bond. -/
def rate := Cut.rho (2 * cutBound p ^ 2)

theorem rate_pos : 0 < rate p :=
  Cut.rho_pos (Cut.replica_constant (one_le_cutBound p))

theorem rate_lt_one : rate p < 1 :=
  Cut.rho_lt_one (Cut.replica_constant (one_le_cutBound p))

theorem rate_tendsto : Filter.Tendsto (fun N : ℕ => rate p ^ N)
    Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos p).le (rate_lt_one p)

theorem weight_estimates (n : ℕ) (S : Finset ℤ) (a : ℤ) (N : ℕ) :
    Cut.Estimates (fun D => W p n (cutSet S a D)) N (cutBound p) := by
  let h := fun i => (-(p.β : ℂ)) • term n p.U p.μ p.h i
  have he : (fun D => W p n (cutSet S a D)) = cutWeight h S a := by
    funext D
    rw [W, Thermal.boltzmann, H, Finset.smul_sum]
    rfl
  rw [he]
  apply cut_estimates S a N (thermalStrength_nonneg p)
  · intro i
    rw [show h i = _ from rfl, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_term ..) (abs_nonneg _)
  · exact fun i j hj => ((term_far p n i j hj).smul_left _).smul_right _
  · intro i
    simp [h, star_smul, term_self]

variable {n N : ℕ} {S T : Finset ℤ} {a : ℤ} {X Y : Mat n}

/-- A nonempty set of deletions gives a separating index. -/
theorem separating_cut {D : Finset ℕ} (a : ℤ) (hd : D ⊆ Finset.range N)
    (hne : D.Nonempty) :
    ∃ k, a ≤ k ∧ k < a + N ∧ ∀ S, k ∉ cutSet S a D := by
  obtain ⟨i, hi⟩ := hne
  have hi' := Finset.mem_range.mp (hd hi)
  refine ⟨a + (i : ℤ), by omega, by omega, fun S hm => ?_⟩
  exact (mem_cutSet.mp hm).2 i hi rfl

/-- Connected expectation in a finite Gibbs state. -/
def cov (n : ℕ) (S : Finset ℤ) (X Y : Mat n) : ℂ :=
  expect p n S (X * Y) - expect p n S X * expect p n S Y

/-- Arbitrary supports in the two half-lines. No parity assumption. -/
theorem cluster (S : Finset ℤ) (hx : X ∈ supp n (Set.Iic a))
    (hy : Y ∈ supp n (Set.Ioi (a + N - 1))) :
    ‖cov p n S X Y‖ ≤ rate p ^ N * (2 * ‖X‖ * ‖Y‖) := by
  have hf (D : Finset ℕ) (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
      (W p n (cutSet S a D) * (X * Y)).trace * (W p n (cutSet S a D)).trace =
        (W p n (cutSet S a D) * X).trace * (W p n (cutSet S a D) * Y).trace := by
    obtain ⟨k, h₁, h₂, hk⟩ := separating_cut a hd hne
    exact factor_at_cut p (hk S) (supp_mono (Set.Iic_subset_Iic.mpr h₁) hx)
      (supp_mono (Set.Ioi_subset_Ioi (show k ≤ a + N - 1 by omega)) hy)
  have h := (weight_estimates p n S a N).cluster (one_le_cutBound p) X Y hf
  simp only [cutSet_empty] at h
  exact h

theorem cluster_rev (S : Finset ℤ) (hx : X ∈ supp n (Set.Ioi (a + N - 1)))
    (hy : Y ∈ supp n (Set.Iic a)) :
    ‖cov p n S X Y‖ ≤ rate p ^ N * (2 * ‖X‖ * ‖Y‖) := by
  have hf (D : Finset ℕ) (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
      (W p n (cutSet S a D) * (X * Y)).trace * (W p n (cutSet S a D)).trace =
        (W p n (cutSet S a D) * X).trace * (W p n (cutSet S a D) * Y).trace := by
    obtain ⟨k, h₁, h₂, hk⟩ := separating_cut a hd hne
    exact factor_at_cut_rev p (hk S)
      (supp_mono (Set.Ioi_subset_Ioi (show k ≤ a + N - 1 by omega)) hx)
      (supp_mono (Set.Iic_subset_Iic.mpr h₁) hy)
  have h := (weight_estimates p n S a N).cluster (one_le_cutBound p) X Y hf
  simp only [cutSet_empty] at h
  exact h

/-- The comparison applies when only terms far to the right differ. -/
theorem compare_right (hx : X ∈ supp n (Set.Iic a))
    (he : ∀ i, i < a + N → (i ∈ S ↔ i ∈ T)) :
    ‖expect p n S X - expect p n T X‖ ≤ rate p ^ N * (‖X‖ + ‖X‖) := by
  have hf (D : Finset ℕ) (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
      expect p n (cutSet S a D) X = expect p n (cutSet T a D) X := by
    obtain ⟨k, h₁, h₂, hk⟩ := separating_cut a hd hne
    have hx' := supp_mono (Set.Iic_subset_Iic.mpr h₁) hx
    rw [left_at_cut p (hk S) hx', left_at_cut p (hk T) hx']
    congr 1
    ext i
    simp only [before, Finset.mem_filter, mem_cutSet]
    by_cases hi : i < k
    · rw [he i (hi.trans h₂)]
    · simp [hi]
  have h := (weight_estimates p n S a N).compare (weight_estimates p n T a N)
    (one_le_cutBound p) X X hf
  simp only [cutSet_empty] at h
  exact h

/-- The comparison applies when only terms far to the left differ. -/
theorem compare_left (hx : X ∈ supp n (Set.Ioi (a + N - 1)))
    (he : ∀ i, a ≤ i → (i ∈ S ↔ i ∈ T)) :
    ‖expect p n S X - expect p n T X‖ ≤ rate p ^ N * (‖X‖ + ‖X‖) := by
  have hf (D : Finset ℕ) (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
      expect p n (cutSet S a D) X = expect p n (cutSet T a D) X := by
    obtain ⟨k, h₁, h₂, hk⟩ := separating_cut a hd hne
    have hx' := supp_mono (Set.Ioi_subset_Ioi (show k ≤ a + N - 1 by omega)) hx
    rw [right_at_cut p (hk S) hx', right_at_cut p (hk T) hx']
    congr 1
    ext i
    simp only [after, Finset.mem_filter, mem_cutSet]
    by_cases hi : i < k
    · simp [hi]
    · rw [he i (h₁.trans (not_lt.mp hi))]
  have h := (weight_estimates p n S a N).compare (weight_estimates p n T a N)
    (one_le_cutBound p) X X hf
  simp only [cutSet_empty] at h
  exact h

/-- Boundary insensitivity, uniform in the length of the observable's support.
The range stops at r+N-1, since the term at i reaches site i+1. -/
theorem compare_inside {l r : ℤ} (_hlr : l ≤ r) (hx : X ∈ supp n (Set.Icc l r))
    (he : ∀ i, l - N ≤ i → i < r + N → (i ∈ S ↔ i ∈ T)) :
    ‖expect p n S X - expect p n T X‖ ≤ 4 * ‖X‖ * rate p ^ N := by
  let U := before S (l - N) ∪ after T (l - N)
  have hu (i : ℤ) : i ∈ U ↔ (i ∈ S ∧ i < l - N) ∨ (i ∈ T ∧ ¬i < l - N) := by
    simp only [U, before, after, Finset.mem_union, Finset.mem_filter]
  have h₁ : ‖expect p n S X - expect p n U X‖ ≤ rate p ^ N * (‖X‖ + ‖X‖) := by
    apply compare_right p (a := r) (supp_mono Set.Icc_subset_Iic_self hx)
    intro i hi
    rw [hu]
    by_cases hi' : i < l - N
    · simp [hi']
    · simp [hi', he i (not_lt.mp hi') hi]
  have h₂ : ‖expect p n U X - expect p n T X‖ ≤ rate p ^ N * (‖X‖ + ‖X‖) := by
    refine compare_left p (a := l - N) (supp_mono ?_ hx) ?_
    · intro i hi
      simp only [Set.mem_Icc, Set.mem_Ioi] at hi ⊢
      omega
    · intro i hi
      simp [hu, not_lt.mpr hi]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (expect p n U X) _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end Hubbard.Line

module

public import Hubbard.LineLocalClustering

/-!
# Gibbs-norm clustering in the infinite Hubbard chain

For the pairing with a star in the first slot the two norms are those of
the original observables in the Gibbs representation. The finite-dimensional
two-copy estimate applies to arbitrary fermionic parities. All four scalar
expectations used in the estimate pass to the thermodynamic limit.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard.Line
open CARTrace ExpLocality

variable (p : Model)

/-- Seminorm of the vector obtained from an observable in the Gibbs representation. -/
def stateNorm (a : ChainAlg) : ℝ := Real.sqrt (state p (star a * a)).re

theorem stateNorm_nonneg (a : ChainAlg) : 0 ≤ stateNorm p a := Real.sqrt_nonneg _

theorem stateNorm_eq (a : ChainAlg) : stateNorm p a = Real.sqrt ‖state p (star a * a)‖ := by
  rw [stateNorm, ← Complex.ofReal_re ‖state p (star a * a)‖,
    Complex.norm_of_nonneg' (state_square p a)]

theorem stateNorm_sq (a : ChainAlg) : stateNorm p a ^ 2 = (state p (star a * a)).re := by
  rw [stateNorm, Real.sq_sqrt (Complex.nonneg_iff.mp (state_square p a)).1]

theorem stateNorm_le (a : ChainAlg) : stateNorm p a ≤ ‖a‖ := by
  rw [stateNorm_eq, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, (norm_state_apply_le p _).trans ?_⟩
  rw [CStarRing.norm_star_mul_self, sq]

@[simp] theorem stateNorm_one : stateNorm p 1 = 1 := by
  simp [stateNorm]

@[simp] theorem stateNorm_translate (x : ℤ) (a : ChainAlg) :
    stateNorm p (translate x a) = stateNorm p a := by
  rw [stateNorm, stateNorm, ← map_star, ← map_mul, state_translate]

theorem norm_state_inner_le (a b : ChainAlg) :
    ‖state p (star a * b)‖ ≤ stateNorm p a * stateNorm p b := by
  rw [stateNorm_eq, stateNorm_eq]
  exact PositiveLinearMap.norm_map_star_mul_le (positiveState p) a b

theorem norm_state_le_stateNorm (a : ChainAlg) : ‖state p a‖ ≤ stateNorm p a := by
  simpa only [stateNorm_one, star_one, one_mul] using norm_state_inner_le p 1 a

theorem norm_chainCov_inner_le (a b : ChainAlg) :
    ‖chainCov p (star a) b‖ ≤ 2 * stateNorm p a * stateNorm p b := by
  have h : ‖state p (star a) * state p b‖ ≤ stateNorm p a * stateNorm p b := by
    rw [state_star, norm_mul, norm_star]
    exact mul_le_mul (norm_state_le_stateNorm p a) (norm_state_le_stateNorm p b)
      (norm_nonneg _) (stateNorm_nonneg p a)
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_state_inner_le p a b) h).trans (le_of_eq (by ring)))

theorem tendsto_stateNorm {X : Family} (hx : Quasi X) :
    Tendsto (fun n => Cut.gibbsNorm (W p n (box n)) (X n)) atTop
      (𝓝 (stateNorm p (ofQuasi hx))) := by
  rw [stateNorm, ← ofQuasi_star, ← ofQuasi_mul]
  exact (Complex.continuous_re.continuousAt.tendsto.comp ((hx.adjoint.mul hx).tendsto_state p)).sqrt

variable {T U : Set ℤ} {k : ℤ} {N : ℕ}

/-- Finite-volume bound, with either ordering of the two spatial supports. -/
theorem cluster_inner {n : ℕ} {X Y : Mat n} (S : Finset ℤ)
    (hx : X ∈ supp n T) (hy : Y ∈ supp n U)
    (hgap : (T ⊆ Set.Iic k ∧ U ⊆ Set.Ioi (k+N-1)) ∨
            (T ⊆ Set.Ioi (k+N-1) ∧ U ⊆ Set.Iic k)) :
    ‖cov p n S (star X) Y‖ ≤
      rate p ^ N * (2 * Cut.gibbsNorm (W p n S) X * Cut.gibbsNorm (W p n S) Y) := by
  have hf (D : Finset ℕ) (hd : D ⊆ Finset.range N) (hne : D.Nonempty) :
      (W p n (cutSet S k D) * (star X * Y)).trace * (W p n (cutSet S k D)).trace =
        (W p n (cutSet S k D) * star X).trace * (W p n (cutSet S k D) * Y).trace := by
    obtain ⟨j, h₁, h₂, hj⟩ := separating_cut k hd hne
    have hl : Set.Iic k ⊆ Set.Iic j := Set.Iic_subset_Iic.mpr h₁
    have hr : Set.Ioi (k+N-1) ⊆ Set.Ioi j := Set.Ioi_subset_Ioi (by omega)
    rcases hgap with h | h
    · exact factor_at_cut p (hj S) (star_mem (supp_mono (h.1.trans hl) hx))
        (supp_mono (h.2.trans hr) hy)
    · exact factor_at_cut_rev p (hj S) (star_mem (supp_mono (h.1.trans hr) hx))
        (supp_mono (h.2.trans hl) hy)
  have h := (weight_estimates p n S k N).cluster_inner (one_le_cutBound p) X Y hf
  simp only [cutSet_empty] at h
  exact h

/-- The Gibbs-norm estimate on the completed infinite algebra for local observables. -/
theorem chainCov_cluster_inner {a b : ChainAlg} (ha : a ∈ alg annihilate T)
    (hb : b ∈ alg annihilate U)
    (hgap : (T ⊆ Set.Iic k ∧ U ⊆ Set.Ioi (k+N-1)) ∨
            (T ⊆ Set.Ioi (k+N-1) ∧ U ⊆ Set.Iic k)) :
    ‖chainCov p (star a) b‖ ≤ rate p ^ N * (2 * stateNorm p a * stateNorm p b) := by
  obtain ⟨X, hx, rfl, hm⟩ := exists_supported_local ha
  obtain ⟨Y, hy, rfl, hn⟩ := exists_supported_local hb
  rw [← ofQuasi_star]
  refine le_of_tendsto_of_tendsto (tendsto_chainCov p hx.quasi.adjoint hy.quasi).norm
    ((((tendsto_stateNorm p hx.quasi).const_mul 2).mul
      (tendsto_stateNorm p hy.quasi)).const_mul (rate p ^ N)) ?_
  filter_upwards [hm, hn] with n hX hY
  exact cluster_inner p (box n) hX hY hgap

/-- Distance to the overlap region of two translates of a common interval. -/
theorem chainCov_Icc_inner {l r : ℤ} {a b : ChainAlg}
    (ha : a ∈ alg annihilate (Set.Icc l r)) (hb : b ∈ alg annihilate (Set.Icc l r))
    (x : ℤ) :
    ‖chainCov p (star a) (translate x b)‖ ≤
      rate p ^ (x.natAbs - (r-l).natAbs) * (2 * stateNorm p a * stateNorm p b) := by
  have ht : translate x b ∈ alg annihilate (Set.Icc (l+x) (r+x)) := by
    refine translate_mem_alg x hb fun i hi => ?_
    simp only [Set.mem_Icc] at hi ⊢
    omega
  let d := x.natAbs - (r-l).natAbs
  rw [← stateNorm_translate p x b]
  by_cases hd : d = 0
  · rw [show x.natAbs - (r-l).natAbs = 0 from hd, pow_zero, one_mul]
    exact norm_chainCov_inner_le ..
  by_cases hx : 0 ≤ x
  · refine chainCov_cluster_inner p (k := r) ha ht (Or.inl ?_)
    constructor <;> intro i hi <;> simp only [Set.mem_Icc, Set.mem_Iic, Set.mem_Ioi] at hi ⊢ <;>
      unfold d at hd <;> omega
  · refine chainCov_cluster_inner p (k := r + x) ha ht (Or.inr ?_)
    constructor <;> intro i hi <;> simp only [Set.mem_Icc, Set.mem_Iic, Set.mem_Ioi] at hi ⊢ <;>
      unfold d at hd <;> omega

end Hubbard.Line
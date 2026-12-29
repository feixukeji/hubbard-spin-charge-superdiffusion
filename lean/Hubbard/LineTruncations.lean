module

public import Hubbard.LineLiebRobinsonIntegral

/-!
# Products and integrals of localized approximants

A sequence of finite-interval approximants records the operator bound
and the truncation error separately. Thus the product rule keeps the
Lieb–Robinson time exponent linear in the maximum of the two times.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line.LR
open CARTrace

variable {a b c d : ℤ} {A B : ChainAlg} {F G : ℕ → ChainAlg} {M N S T : ℝ}

/-- The actual local algebras are finite dimensional and complete. -/
theorem finite_interval (a b : ℤ) :
    FiniteDimensional ℂ (alg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule := by
  let n := a.natAbs + b.natAbs
  have hs : Set.Icc a b ⊆ (box n : Set ℤ) := by
    intro i hi
    rw [Set.mem_Icc] at hi
    rw [Finset.mem_coe, mem_box]
    unfold n
    omega
  let f := (boxEmbed n).toAlgHom.toLinearMap
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f)
  intro X hx
  have he := alg_mono (c := annihilate) hs hx
  rw [← range_boxEmbed] at he
  exact he

theorem integral_mem {f : ℝ → ChainAlg} (hf : Continuous f)
    (hm : ∀ s, f s ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    (∫ s in (0:ℝ)..t, f s) ∈ alg annihilate (Set.Icc a b) := by
  let E := (alg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule
  let g : ℝ → E := fun s => ⟨f s, hm s⟩
  have hg : Continuous g := hf.subtype_mk _
  let _ : FiniteDimensional ℂ E := finite_interval a b
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have he := E.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 t) |>.symm
  change E.subtypeL (∫ s in (0:ℝ)..t, g s) = (∫ s in (0:ℝ)..t, f s) at he
  rw [← he]
  exact Subtype.property _

/-- Local orbits with a uniform size bound and a separate error amplitude. -/
structure Truncations (a b : ℤ) (M S : ℝ) (A : ChainAlg) (F : ℕ → ChainAlg) : Prop where
  mem : ∀ r : ℕ, F r ∈ alg annihilate (Set.Icc (a-r) (b+r))
  bound : ‖A‖ ≤ M
  bounded : ∀ r : ℕ, ‖F r‖ ≤ M
  error : ∀ r : ℕ, ‖A-F r‖ ≤ S * Real.exp (-(r:ℝ))

namespace Truncations

theorem error_approx (h : Truncations a b M S A F) (r : ℕ) :
    Approx (a-r) (b+r) (S * Real.exp (-(r:ℝ))) (A - F r) := by
  refine ⟨h.error r, fun s => ?_⟩
  have hm := h.mem (r+s)
  rw [Nat.cast_add, ← sub_sub, ← add_assoc] at hm
  refine ⟨_, sub_mem hm (expanded_mem (r := s) (h.mem r)), ?_⟩
  rw [sub_sub_sub_cancel_right, mul_assoc, ← Real.exp_add, ← neg_add, ← Nat.cast_add]
  exact h.error _

theorem shifted (h : Truncations a b M S A F) (x : ℤ) :
    Truncations (a+x) (b+x) M S (translate x A) (fun r => translate x (F r)) := by
  refine ⟨fun r => translate_mem_alg x (h.mem r) ?_, by rw [norm_translate]; exact h.bound,
    fun r => by rw [norm_translate]; exact h.bounded r,
    fun r => by rw [← map_sub, norm_translate]; exact h.error r⟩
  intro i hi
  rw [Set.mem_Icc] at hi ⊢
  omega

theorem product (h : Truncations a b M S A F) (g : Truncations c d N T B G) :
    Truncations (min a c) (max b d) (M*N) (S*N + M*T) (A*B) (fun r => F r * G r) := by
  refine ⟨?_, norm_mul_le_of_le h.bound g.bound,
    fun r => norm_mul_le_of_le (h.bounded r) (g.bounded r), ?_⟩
  · intro r
    exact mul_mem
      (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) (h.mem r))
      (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) (g.mem r))
  · intro r
    rw [show A*B - F r * G r = (A-F r)*B + F r*(B-G r) by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    refine (norm_add_le_of_le (norm_mul_le_of_le (h.error r) g.bound)
      (norm_mul_le_of_le (h.bounded r) (g.error r))).trans_eq ?_
    ring

end Truncations

variable (p : Model)

theorem flow_truncations (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    Truncations a b ‖A‖ (‖A‖ * Real.exp (8 * Real.exp 1 * |t| - 1))
      (flow p t A) (fun r => internal p (a-r) (b+r) t A) := by
  refine ⟨fun r => internal_mem p (expanded_mem ha) t, (norm_flow p t A).le,
    fun r => (norm_internal p (expanded_mem ha) t).le, fun r => ?_⟩
  rw [mul_assoc, ← Real.exp_add, show 8 * Real.exp 1 * |t| - 1 + -(r:ℝ) =
    8 * Real.exp 1 * |t| - (r+1 : ℝ) by ring]
  exact lieb_robinson p hab ha r t

theorem integrated_truncations (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    Truncations a b (‖A‖ * |t|) (‖A‖ * Real.exp (8 * Real.exp 1 * |t| - 1) * |t|)
      (∫ s in (0:ℝ)..t, flow p s A) (fun r => ∫ s in (0:ℝ)..t, internal p (a-r) (b+r) s A) := by
  refine ⟨fun r => integral_mem (continuous_internal p _ _ A)
    (internal_mem p (expanded_mem ha)) t, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (fun s _ => (norm_flow p s A).le)
  · intro r
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (fun s _ => (norm_internal p (expanded_mem (r := r) ha) s).le)
  · intro r
    rw [mul_right_comm _ |t|, mul_assoc ‖A‖, ← Real.exp_add, show
      8 * Real.exp 1 * |t| - 1 + -(r:ℝ) = 8 * Real.exp 1 * |t| - (r+1 : ℝ) by ring]
    exact integrated_internal p hab ha r t

/-- Subtracting the expectation makes the approximation exactly centred. -/
def centred (A : ChainAlg) : ChainAlg := A - state p A • (1 : ChainAlg)

@[simp] theorem state_centred (A : ChainAlg) : state p (centred p A) = 0 := by
  simp [centred]

theorem norm_centred (A : ChainAlg) : ‖centred p A‖ ≤ 2 * ‖A‖ := by
  refine (norm_sub_le A _).trans ?_
  rw [norm_smul, norm_one_line, mul_one, two_mul]
  exact add_le_add le_rfl (norm_state_apply_le p A)

theorem Truncations.centre (h : Truncations a b M S A F) :
    Truncations a b (2*M) (2*S) (centred p A) (fun r => centred p (F r)) := by
  refine ⟨fun r => sub_mem (h.mem r) ((alg annihilate _).smul_mem (one_mem _) _),
    (norm_centred p A).trans (mul_le_mul_of_nonneg_left h.bound (by norm_num)),
    fun r => (norm_centred p _).trans (mul_le_mul_of_nonneg_left (h.bounded r) (by norm_num)),
    fun r => ?_⟩
  have he : centred p A - centred p (F r) = centred p (A-F r) := by
    rw [centred, centred, centred, map_sub, sub_smul, sub_sub_sub_comm]
  rw [he, mul_assoc]
  exact (norm_centred p _).trans (mul_le_mul_of_nonneg_left (h.error r) (by norm_num))

/-- No membership assumption on the linear span of single orbits is needed
for finite products or operator-valued integrals. -/
theorem Approx.absolute_sum (h : Approx a b S A) :
    Summable (pairAt p A A) ∧
    (∑' x : ℤ, ‖pairAt p A A x‖) ≤ (cost p (b-a).natAbs * S)^2 := by
  have hs := (hasSum_ratio p ((b-a).natAbs+2)).mul_right (14*S^2)
  have ht := Summable.of_norm_bounded hs.summable (h.cluster p)
  refine ⟨ht, (ht.norm.tsum_le_tsum (h.cluster p) hs.summable).trans ?_⟩
  have hp := sub_pos.mpr (ratio_lt_one p)
  rw [hs.tsum_eq, Nat.cast_add, Nat.cast_ofNat, cost, mul_pow, Real.sq_sqrt (by positivity)]
  linarith [sq_nonneg S]

open scoped ComplexOrder in
theorem Approx.momentum (k : ℝ) (h : Approx a b S A) :
    0 ≤ momentumPair p k A A ∧ ‖momentumPair p k A A‖ ≤ (cost p (b-a).natAbs * S)^2 := by
  obtain ⟨hs, ht⟩ := h.absolute_sum p
  refine ⟨chainCov_phase_sum_nonneg p k hs,
    (norm_tsum_le_tsum_norm (summable_phase_mul k hs).norm).trans ?_⟩
  simpa only [norm_mul, norm_phase, one_mul] using ht

open scoped ComplexOrder in
theorem Truncations.momentum_error (k : ℝ) (h : Truncations a b M S A F) (r : ℕ) :
    0 ≤ momentumPair p k (A-F r) (A-F r) ∧
    ‖momentumPair p k (A-F r) (A-F r)‖ ≤
      (cost p ((b+r)-(a-r)).natAbs * (S * Real.exp (-(r:ℝ))))^2 :=
  (h.error_approx r).momentum p k

end Hubbard.Line.LR

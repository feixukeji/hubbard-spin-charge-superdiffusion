module

public import Hubbard.LineFiberFlow
public import Hubbard.LineModeContinuity

/-!
# Time integration in the common Fourier fibre

Dominated convergence identifies the current integrated in the observable
algebra with the Bochner integral of its Fourier vectors. Equality of the
two-time kernels identifies the latter norm with the original momentum norm.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard.Line.GNS
open GibbsLR CARTrace

variable (p : Model) (k : ℝ) {u : Space p} {a b : ℤ} {A : ChainAlg}

instance spaceReal : InnerProductSpace ℝ (Space p) :=
  InnerProductSpace.rclikeToReal ℂ _

theorem envelope_mono {s t : ℝ} (hst : |s| ≤ |t|) (i : ℤ) :
    envelope p s i ≤ envelope p t i := by
  have h₀ := speed_nonneg p
  have h₁ := GibbsLR.amplitude_pos p
  unfold envelope
  gcongr

theorem Regular.dominated (hu : Regular p u) (t : ℝ) :
    ∃ D : ℤ → ℝ, Summable D ∧
      ∀ i s, |s| ≤ |t| → ‖F p i (run p s u)‖ ≤ D i := by
  have he : Summable (envelope p t) := by
    simpa only [pow_zero, one_mul] using summable_envelope p t 0
  let D : ℤ × ℤ → ℝ := fun q => envelope p t (q.1-q.2) * ‖F p q.2 u‖
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
    toFun q := (q.1+q.2, q.2)
    invFun q := (q.1-q.2, q.2)
    left_inv q := by simp
    right_inv q := by simp }
  have hs : Summable D := by
    apply e.summable_iff.mp
    have hm := he.mul_of_nonneg (show Summable _ from hu)
      (fun i => (envelope_pos p t i).le) (fun _ => norm_nonneg _)
    simpa only [Function.comp_def, D, e, Equiv.coe_fn_mk, add_sub_cancel_right] using hm
  refine ⟨_, hs.prod, ?_⟩
  intro i s hst
  let L := (F p i).comp (run p s).toContinuousLinearMap
  have hL (j : ℤ) : ‖L (F p j u)‖ ≤ D (i,j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (envelope_mono p hst (i-j)) (norm_nonneg _))
    simpa only [F_F, L, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using propagation p i j (F p j u) s
  have hm := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hL (hs.prod_factor i)
  have hsum := L.map_tsum (hasSum_F p u).summable
  rw [tsum_F] at hsum
  change ‖L u‖ ≤ _
  rw [hsum]
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum hL (hs.prod_factor i))

theorem abs_interval {s t : ℝ} (h : s ∈ Set.uIoc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIoc.mp h with h|h
  · rw [abs_of_nonneg h.1.le, abs_of_nonneg (h.1.le.trans h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.le.trans h.2)]
    exact neg_le_neg h.1.le

theorem ket_integral (A : ChainAlg) (t : ℝ) :
    ket p (∫ s in (0:ℝ)..t, flow p s A) = ∫ s in (0:ℝ)..t, run p s (ket p A) := by
  simp only [run_ket]
  exact ((ketL p).intervalIntegral_comp_comm ((continuous_flow p A).intervalIntegrable 0 t)).symm

theorem continuous_run_ket (A : ChainAlg) : Continuous (fun s => run p s (ket p A)) := by
  simp only [run_ket]
  exact (continuous_ket p).comp (continuous_flow p A)

theorem regular_integral (ha : Regular p (ket p A)) (t : ℝ) :
    Regular p (ket p (∫ s in (0:ℝ)..t, flow p s A)) := by
  obtain ⟨D,hD,hd⟩ := ha.dominated p t
  rw [ket_integral]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hD.mul_right |t|)
  intro i
  rw [← (F p i).intervalIntegral_comp_comm ((continuous_run_ket p A).intervalIntegrable 0 t)]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (fun s hs => hd i s (abs_interval hs))

def pieceL (i : ℤ) : Space p →L[ℂ] Space p :=
  phase k (-i) • ((shift p (-i)).toContinuousLinearMap.comp (F p i))

theorem fiber_integral (ha : Regular p (ket p A)) (t : ℝ) :
    fiber p k (ket p (∫ s in (0:ℝ)..t, flow p s A)) =
      integrated (fun s => fiber p k (run p s (ket p A))) t := by
  obtain ⟨D,hD,hd⟩ := ha.dominated p t
  have h : HasSum (fun i => ∫ s in (0:ℝ)..t, pieceL p k i (run p s (ket p A)))
      (integrated (fun s => fiber p k (run p s (ket p A))) t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => D i)
      ?_ ?_ ?_ ?_ ?_
    · intro i
      exact ((pieceL p k i).continuous.comp (continuous_run_ket p A)).aestronglyMeasurable
    · intro i
      refine Eventually.of_forall fun s hs => ?_
      change ‖piece p k (run p s (ket p A)) i‖ ≤ _
      rw [norm_piece]
      exact hd i s (abs_interval hs)
    · exact Eventually.of_forall fun _ _ => hD
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ => (summable_piece p k (ha.evolve p s)).hasSum
  rw [ket_integral, fiber, ← h.tsum_eq]
  refine tsum_congr fun i => ?_
  exact ((pieceL p k i).intervalIntegral_comp_comm
    ((continuous_run_ket p A).intervalIntegrable 0 t)).symm

theorem inner_fiber_mode (ha : A ∈ alg annihilate (Set.Icc a b)) (s t : ℝ) :
    inner ℂ (fiber p k (run p s (ket p A))) (fiber p k (run p t (ket p A))) =
      inner ℂ (modeFlow p k s (vector p k (alg_mem_span p ha)))
        (modeFlow p k t (vector p k (alg_mem_span p ha))) := by
  have hr (r : ℝ) : Regular p (ket p (flow p r A)) := by
    rw [← run_ket]
    exact Regular.evolve p (summable_F_norm p ha) r
  rw [run_ket, run_ket, inner_fiber_ket p k (hr s) (hr t),
    modeFlow_vector, modeFlow_vector, inner_vector]

theorem continuous_fiber_run (ha : A ∈ alg annihilate (Set.Icc a b)) :
    Continuous (fun s => fiber p k (run p s (ket p A))) := by
  let f := fun t => modeFlow p k t (vector p k (alg_mem_span p ha))
  have h (s t : ℝ) : ‖fiber p k (run p s (ket p A)) - fiber p k (run p t (ket p A))‖ =
      ‖f s - f t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_fiber_mode p k ha, f]
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp only [h]
  exact tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_modeFlow p k _).tendsto t)

theorem norm_integrated_kernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {j : ℝ → V} (hj : Continuous j) (t : ℝ) :
    ‖integrated j t‖ ^ 2 = ∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..t, inner ℝ (j s) (j r) := by
  have hf := hj.intervalIntegrable (μ := volume) 0 t
  have he (v : V) : (∫ s in (0:ℝ)..t, inner ℝ v (j s)) = inner ℝ v (integrated j t) :=
    (innerSL ℝ v).intervalIntegral_comp_comm hf
  simp_rw [he, real_inner_comm (integrated j t)]
  rw [he, real_inner_self_eq_norm_sq]

theorem norm_integrated_fiber (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    ‖integrated (fun s => fiber p k (run p s (ket p A))) t‖ =
      ‖integrated (fun s => modeFlow p k s (vector p k (alg_mem_span p ha))) t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_integrated_kernel (continuous_fiber_run p k ha),
    norm_integrated_kernel (continuous_modeFlow p k _)]
  simp only [real_inner_eq_re_inner ℂ, inner_fiber_mode p k ha]

theorem momentumPair_integrated (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    momentumPair p k (∫ s in (0:ℝ)..t, flow p s A) (∫ s in (0:ℝ)..t, flow p s A) =
      (‖integrated (fun s => modeFlow p k s (vector p k (alg_mem_span p ha))) t‖ : ℂ) ^ 2 := by
  have hr : Regular p (ket p A) := summable_F_norm p ha
  rw [← inner_fiber_ket p k (regular_integral p hr t) (regular_integral p hr t),
    fiber_integral p k hr, inner_self_eq_norm_sq_to_K, norm_integrated_fiber p k ha]
  rfl

theorem momentumPair_integrated_current (q : Channel) (t : ℝ) :
    momentumPair p k (∫ s in (0:ℝ)..t, flow p s (currentOp q 0))
      (∫ s in (0:ℝ)..t, flow p s (currentOp q 0)) =
      (‖integrated (fun s => modeFlow p k s (currentMode p q k)) t‖ : ℂ) ^ 2 :=
  momentumPair_integrated p k (currentOp_mem q 0) t

end Hubbard.Line.GNS

module

public import Hubbard.LineStripComparison
public import Hubbard.LineCutIncrement
public import Hubbard.YangianOverlapIdentity

/-!
# The infinite-volume Duhamel–Yangian overlap

The representative below is a finite sum of microscopic spin bilinears
and a bond current. The cutoff is removed only after forming the
infinite-volume, zero-momentum Duhamel product at that cutoff.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line
open CARTrace Yangian Spin

theorem star_COp_of_ne {x y : ℤ} (hxy : x ≠ y) : star (COp x y) = COp x y := by
  have hc (s t : Spin) : Commute (S annihilate y s) (S annihilate x t) :=
    even_comm car_line (Set.disjoint_singleton.mpr hxy.symm)
      (E_even (Set.mem_singleton y) (Set.mem_singleton y) s (opp s))
      (evenAlg_le (E_even (Set.mem_singleton x) (Set.mem_singleton x) t (opp t)))
  simp only [COp_eq,C3,cross,star_smul,star_sub,star_mul,star_ladder_spin,opp,Complex.star_def,
    map_div₀, Complex.conj_I, map_ofNat,neg_div,neg_smul]
  rw [(hc up down).eq,(hc down up).eq,← smul_neg,neg_sub]

theorem ofQuasi_local_sum {ι : Type*} (s : Finset ι) {f : ι → Family} (h : ∀ i, Local (f i)) :
    ofQuasi (Local.sum (S := s) (fun i _ => h i)).quasi = ∑ i ∈ s, ofQuasi (h i).quasi := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.sum_empty, ← ofQuasi_zero]
    exact ofQuasi_congr _ _ (Filter.Eventually.of_forall fun _ => by rw [Finset.sum_empty])
  | insert i s hi ih =>
    conv_rhs => rw [Finset.sum_insert hi, ← ih, ← ofQuasi_add]
    exact ofQuasi_congr _ _ (Filter.Eventually.of_forall fun _ => by rw [Finset.sum_insert hi])

variable (p : Model)

def cutYAt (R : ℕ) : Family :=
  (∑ i ∈ Finset.range (2*R), yangianCutoff R (i+1) • CAt 0 ((i+1:ℕ):ℤ)) +
    (yangianCutoff R 1 / (p.U:ℂ)) • currentAt .spin 0

theorem cutYAt_local (R : ℕ) : Local (cutYAt p R) :=
  (Local.sum (S := Finset.range (2*R)) (fun i _ =>
    (CAt_local 0 ((i+1:ℕ):ℤ)).smul (yangianCutoff R (i+1)))).add
      ((currentAt_local .spin 0).smul _)

theorem cutYAt_eq (R : ℕ) : ofQuasi (cutYAt_local p R).quasi =
    (∑ i ∈ Finset.range (2*R), yangianCutoff R (i+1) • COp 0 ((i+1:ℕ):ℤ)) +
      (yangianCutoff R 1 / (p.U:ℂ)) • currentOp .spin 0 := by
  have h (i : ℕ) := (CAt_local 0 ((i+1:ℕ):ℤ)).smul (yangianCutoff R (i+1))
  refine (ofQuasi_add (Local.sum (S := Finset.range (2*R)) (fun i _ => h i)).quasi
    ((currentAt_local .spin 0).smul (yangianCutoff R 1 / (p.U:ℂ))).quasi).trans ?_
  rw [ofQuasi_local_sum _ h]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => ofQuasi_smul (CAt_local 0 ((i+1:ℕ):ℤ)).quasi _)
    (ofQuasi_smul (currentAt_local .spin 0).quasi _)

theorem cutYAt_self (R : ℕ) : IsSelfAdjoint (ofQuasi (cutYAt_local p R).quasi) := by
  rw [IsSelfAdjoint,cutYAt_eq,star_add,star_sum,star_smul,star_currentOp]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, star_COp_of_ne (by omega)]
    simp [yangianCutoff]
  · simp [yangianCutoff]

theorem vector_cutYAt (R : ℕ) :
    vector p 0 (local_mem_span p (cutYAt_local p R)) = cutY p R := by
  have h (i : ℕ) := (lineSpan p).smul_mem (yangianCutoff R (i+1)) (COp_mem p 0 ((i+1:ℕ):ℤ))
  have hs := (lineSpan p).sum_mem (t := Finset.range (2*R)) (fun i _ => h i)
  have hc := (lineSpan p).smul_mem (yangianCutoff R 1 / (p.U:ℂ))
    (local_mem_span p (currentAt_local .spin 0))
  refine (vector_congr p 0 _ ((lineSpan p).add_mem hs hc) (cutYAt_eq p R)).trans ?_
  rw [vector_add p 0 hs hc,vector_sum p 0 (Finset.range (2*R)) h,cutY,yangianY,lineCurrent_at_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => vector_smul p 0 (COp_mem p 0 ((i+1:ℕ):ℤ)) _)
    (vector_smul p 0 (local_mem_span p (currentAt_local .spin 0)) _)

theorem cutYAt_delta_norm (hf : p.h = 0) (hU : p.U ≠ 0) {R : ℕ} (hr : 0 < R) :
    ‖vector p 0 (local_mem_span p ((cutYAt_local p R).delta_local p))‖ = ‖cutDY p R‖ := by
  have hd := (cutYAt_local p R).hasDerivAt_modeFlow p 0 0
  rw [modeFlow_zero,vector_cutYAt] at hd
  have hy : HasDerivAt (fun s => modeFlow p 0 s (cutY p R)) (cutDY p R) 0 :=
    cutY_generator p hf hU hr
  have h := congrArg norm (hd.unique hy)
  rwa [norm_smul,Complex.norm_I,one_mul] at h

def cutY_duhamel (R : ℕ) : ℝ :=
  stripAverage p.β (sumOrbit p (currentAt_local .spin 0) (cutYAt_local p R)) 0

theorem cutY_duhamel_diff (hβ : 0 < p.β) (hf : p.h = 0) (hU : p.U ≠ 0)
    {R : ℕ} (hr : 0 < R) :
    |cutY_duhamel p R - inner ℝ (lineCurrent p .spin 0) (cutY p R)| ≤
      p.β * ‖lineCurrent p .spin 0‖ * ‖cutDY p R‖ := by
  have h := stripAverage_diff p hβ (currentAt_local .spin 0) (cutYAt_local p R)
    (star_currentOp .spin 0) (cutYAt_self p R)
  rwa [← lineCurrent_at_zero,vector_cutYAt,cutYAt_delta_norm p hf hU hr] at h

theorem tendsto_cutDY (hf : p.h = 0) : Tendsto (cutDY p) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := cutDY_bound p hf
  refine squeeze_zero_norm' (a := fun R : ℕ => C / Real.sqrt R) ?_
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with R hR hr
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt R)).mpr hR

theorem cutY_duhamel_limit (hβ : 0 < p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    Tendsto (cutY_duhamel p) atTop (𝓝 (ordinaryEdge p)) := by
  have he : Tendsto (fun R => cutY_duhamel p R - inner ℝ (lineCurrent p .spin 0) (cutY p R))
      atTop (𝓝 0) := by
    have h := (tendsto_cutDY p hf).norm.const_mul (p.β * ‖lineCurrent p .spin 0‖)
    rw [norm_zero,mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with R hr
    rw [Real.norm_eq_abs]
    exact cutY_duhamel_diff p hβ hf hU hr
  simpa only [sub_add_cancel,zero_add] using he.add (cutY_symmetrised_limit p hf hU)

end Hubbard.Line

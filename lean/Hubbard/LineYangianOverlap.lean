module

public import Hubbard.LineTransverse
public import Hubbard.YangianGenerators
public import Hubbard.YangianMode

/-!
# The current overlap of the evolved Yangian derivative

All operators are those of the thermal Hilbert space of the completed line.
The two ladder terms are estimated separately. Summing the two displacement
bands uses only the variation of the cutoff.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace Spin Yangian

variable (p : Model) {r : ℤ} {m R : ℕ} {t : ℝ} {M : ℝ} {X : Spin → ChainAlg}

theorem transverse_cross_pairAt
    (hx : ∀ s, X s ∈ evenAlg annihilate (around 0 1))
    (hx0 : ∀ s, state p (X s) = 0) (hx' : ∀ s, ‖X s‖ ≤ M)
    (hg : 36 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) (z : ℤ) :
    ‖pairAt p (currentOp .spin 0) (flow p t (cross X (S annihilate r))) z‖ ≤
      bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (260 * M) := by
  have hp := bandRate_pos p
  have hM := (norm_nonneg _).trans (hx' up)
  have hu (s u : Spin) :
      ‖pairAt p (currentOp .spin 0) (flow p t (X s * S annihilate r u)) z‖ ≤
        bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (260*M) := by
    have h := three_point_flow p (evenAlg_le (currentOp_even_around .spin 0))
      (hx s) (S_even 0 u) (state_currentOp ..) (hx0 s) (state_S ..) hg ht z
    rw [translate_S,zero_add] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (norm_currentOp .spin 0)
      (by norm_num : (0:ℝ) ≤ 130)) (hx' s) (norm_nonneg _) (by norm_num))
      (norm_S_le 0 u) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have sub (A B : ChainAlg) : pairAt p (currentOp .spin 0) (A-B) z =
      pairAt p (currentOp .spin 0) A z - pairAt p (currentOp .spin 0) B z := by
    rw [eq_sub_iff_add_eq,← pairAt_add_right, sub_add_cancel]
  rw [cross,map_smul,map_sub,pairAt_smul_right,sub,norm_mul,norm_div,Complex.norm_I,
    Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hu up down) (hu down up))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem transverse_cross_momentum (k : ℝ)
    (hx : ∀ s, X s ∈ evenAlg annihilate (around 0 1))
    (hx0 : ∀ s, state p (X s) = 0) (hx' : ∀ s, ‖X s‖ ≤ M)
    (hg : 36 ≤ r.natAbs) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) :
    ‖momentumPair p k (currentOp .spin 0) (flow p t (cross X (S annihilate r)))‖ ≤
      bandRate p ^ r.natAbs * bandMass p * (260*M) := by
  obtain ⟨hs,hh⟩ := band_sum p (transverse_cross_pairAt p hx hx0 hx' hg ht)
  refine (norm_tsum_le_tsum_norm (summable_phase_mul k hs).norm).trans ?_
  simpa only [norm_mul,norm_phase,one_mul] using hh

theorem current_JSOp (hg : 36 ≤ r.natAbs)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) :
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (vector p 0 (JSOp_mem p 0 r)))‖ ≤
      bandRate p ^ r.natAbs * bandMass p * 520 := by
  rw [lineCurrent_at_zero,modeFlow_vector,inner_vector, JSOp_eq, JS3]
  exact (transverse_cross_momentum p 0 (J_even 0) (state_J p 0 (0+1))
    (norm_J_le 0 (0+1)) hg ht).trans_eq (by ring)

theorem current_yangianC (hg : 36 ≤ m) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (m:ℝ)) :
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (yangianC p m))‖ ≤
      bandRate p ^ m * bandMass p * 260 := by
  rw [lineCurrent_at_zero,yangianC,modeFlow_vector,inner_vector,COp_eq,C3]
  have h := transverse_cross_momentum p 0 (r := m) (t := t) (S_even 0) (state_S p 0)
    (norm_S_le 0) (by simpa using hg) (by simpa using ht)
  rw [Int.natAbs_natCast,mul_one] at h
  exact h

theorem current_yangianB (hR : 36 ≤ R) (hg : R ≤ m)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ)) :
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (yangianB p m))‖ ≤
      bandRate p ^ R * bandMass p * 1040 := by
  have hp := bandMass_pos p
  have h (r : ℤ) (hr : R ≤ r.natAbs) :
      ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (vector p 0 (JSOp_mem p 0 r)))‖ ≤
        bandRate p ^ R * bandMass p * 520 := by
    refine (current_JSOp p (hR.trans hr) (ht.trans (by exact_mod_cast hr))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (bandRate_pos p).le (bandRate_lt_one p).le hr) hp.le) (by norm_num)
  rw [yangianB,map_add,inner_add_right]
  exact (norm_add_le_of_le (h (m+1) (by omega)) (h (-m) (by omega))).trans_eq (by ring)

/-- The spatially summed estimate for the two bands in (dy). The first
nonconstant weight is at distance at least R. -/
theorem current_yangianTail (w : ℕ → ℂ) (n : ℕ) (hR : 36 ≤ R)
    (hw : ∀ i < R, w i = w (i+1)) (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ)) :
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (yangianTail p w n))‖ ≤
      (∑ i ∈ Finset.range n, ‖weightDiff w (i+1)‖) *
        (bandRate p ^ R * bandMass p * 1040) := by
  rw [yangianTail,map_sum,inner_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,inner_smul_right,norm_mul]
  by_cases h : R ≤ i+1
  · exact mul_le_mul_of_nonneg_left (current_yangianB p hR h ht) (norm_nonneg _)
  · simp only [weightDiff,hw (i+1) (by omega),sub_self,norm_zero,zero_mul,le_refl]

end Hubbard.Line
module

public import Hubbard.OverlapStrip
public import Hubbard.LineYangianDuhamelLimit
public import Hubbard.LineYangianNorm

/-! # Independence of the cutoff profile in Lemma 1.2 -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line.Overlap

def speed : ℝ := 96 * (8 * Real.exp 1)

variable (p : Model)

def cost := bandMass p * 260 +
  ‖lineCurrent p .spin 0‖ * Real.sqrt (bandMass p * crossCost p)

theorem cost_pos : 0 < cost p := by
  have := bandMass_pos p
  unfold cost
  positivity

theorem damped_pair {m : ℕ} (hm : 36 ≤ m) (t : ℝ) :
    Real.exp (-(speed*t)^2) *
      ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (yangianC p m))‖ ≤
      bandRate p ^ m * cost p := by
  have hp := bandRate_pos p
  have hn := bandMass_pos p
  have hx := crossCost_pos p
  by_cases ht : speed * |t| ≤ m
  · rw [speed,mul_assoc] at ht
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg _)))).trans ((current_yangianC p hm ht).trans ?_)
    rw [mul_assoc,cost]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hd : Real.exp (-(speed*t)^2) ≤ bandRate p ^ m := by
    have ha : (m:ℝ) ≤ |speed*t| := by
      rw [abs_mul,abs_of_pos (by unfold speed; positivity : 0 < speed)]
      exact (not_le.mp ht).le
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) ha 2
    rw [sq_abs] at h₁
    rw [bandRate,← Real.exp_nat_mul,Real.exp_le_exp]
    have h₂ : (-1:ℝ) ≤ max (-1) (Real.log (rate p)) / 192 := by
      linarith [le_max_left (-1:ℝ) (Real.log (rate p))]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m)]
  refine mul_le_mul hd ?_ (norm_nonneg _) (by positivity)
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [LinearIsometry.norm_map,cost]
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _))
  simpa only [sub_self,Int.natAbs_zero,pow_zero,one_mul,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_norm] using yangianC_pair p m m

/-- Density of the cutoff Yangian on the actual finite boxes, read at zero. -/
def test (w : ℕ → ℝ) (n : ℕ) : Family :=
  (∑ i ∈ Finset.range (2*n), (w (i+1):ℂ) • CAt 0 ((i+1:ℕ):ℤ)) +
    ((w 1:ℂ) / (p.U:ℂ)) • currentAt .spin 0

theorem test_local (w : ℕ → ℝ) (n : ℕ) : Local (test p w n) :=
  (Local.sum (S := Finset.range (2*n)) (fun i _ =>
    (CAt_local 0 ((i+1:ℕ):ℤ)).smul (w (i+1)))).add ((currentAt_local .spin 0).smul _)

theorem test_eq (w : ℕ → ℝ) (n : ℕ) : ofQuasi (test_local p w n).quasi =
    (∑ i ∈ Finset.range (2*n), (w (i+1):ℂ) • COp 0 ((i+1:ℕ):ℤ)) +
      ((w 1:ℂ) / (p.U:ℂ)) • currentOp .spin 0 := by
  have h (i : ℕ) := (CAt_local 0 ((i+1:ℕ):ℤ)).smul (w (i+1))
  refine (ofQuasi_add (Local.sum (S := Finset.range (2*n)) (fun i _ => h i)).quasi
    ((currentAt_local .spin 0).smul ((w 1:ℂ) / (p.U:ℂ))).quasi).trans ?_
  rw [ofQuasi_local_sum _ h]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => ofQuasi_smul (CAt_local 0 ((i+1:ℕ):ℤ)).quasi _)
    (ofQuasi_smul (currentAt_local .spin 0).quasi _)

theorem test_self (w : ℕ → ℝ) (n : ℕ) : IsSelfAdjoint (ofQuasi (test_local p w n).quasi) := by
  rw [IsSelfAdjoint,test_eq,star_add,star_sum,star_smul,star_currentOp]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul,star_COp_of_ne (by omega)]
    simp
  · simp

theorem test_vector (w : ℕ → ℝ) (n : ℕ) :
    vector p 0 (local_mem_span p (test_local p w n)) =
      yangianY p (fun i => (w i:ℂ)) (2*n) := by
  have h (i : ℕ) := (lineSpan p).smul_mem (w (i+1):ℂ) (COp_mem p 0 ((i+1:ℕ):ℤ))
  have hs := (lineSpan p).sum_mem (t := Finset.range (2*n)) (fun i _ => h i)
  have hc := (lineSpan p).smul_mem ((w 1:ℂ) / (p.U:ℂ)) (local_mem_span p (currentAt_local .spin 0))
  refine (vector_congr p 0 _ ((lineSpan p).add_mem hs hc) (test_eq p w n)).trans ?_
  rw [vector_add p 0 hs hc,vector_sum p 0 (Finset.range (2*n)) h,yangianY,lineCurrent_at_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => vector_smul p 0 (COp_mem p 0 ((i+1:ℕ):ℤ)) _)
    (vector_smul p 0 (local_mem_span p (currentAt_local .spin 0)) _)

def pairing (w : ℕ → ℝ) (n : ℕ) :=
  sumOrbit p (currentAt_local .spin 0) (test_local p w n)

theorem pairing_real (w : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    pairing p w n t = inner ℂ (lineCurrent p .spin 0)
      (modeFlow p 0 t (yangianY p (fun i => (w i:ℂ)) (2*n))) := by
  rw [pairing,lineCurrent_at_zero,← test_vector,inner_local_real p _ _ (z := 1)
    (by rw [one_smul]; exact star_currentOp .spin 0),one_mul]

def bound (B : ℝ) (n : ℕ) := ((2*n:ℕ):ℝ) * bandRate p ^ n * ((B+1) * cost p)

theorem bound_limit (B : ℝ) : Tendsto (bound p B) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (bandRate_pos p).le
    (bandRate_lt_one p)).mul_const (2*((B+1)*cost p))
  rw [zero_mul] at h
  exact h.congr fun n => by unfold bound; push_cast; ring

theorem pairing_bound {w : ℕ → ℝ} {B : ℝ} {n : ℕ} (hn : 36 ≤ n)
    (hw : ∀ i, i < n → w i = 1) (hb : ∀ i, |w i| ≤ B) (t : ℝ) :
    Real.exp (-(speed*t)^2) *
      ‖pairing p w n t - pairing p (fun i => cutoffProfile n i) n t‖ ≤ bound p B n := by
  have hn' : 0 < n := by omega
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hp := bandRate_pos p
  have hc := cost_pos p
  rw [pairing_real,pairing_real,← inner_sub_right,← map_sub,yangianY,yangianY,
    hw 1 (by omega),cutoffProfile_one hn' hn',add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib,map_sum,inner_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  conv_rhs =>
    rw [bound,mul_assoc,← Finset.card_range (2*n),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i+1 < n
  · rw [hw _ hi,cutoffProfile_one hn' hi.le,sub_self,map_zero,inner_zero_right,norm_zero,mul_zero]
    positivity
  have he : ‖(w (i+1):ℂ) - (cutoffProfile n (i+1:ℕ):ℂ)‖ ≤ B+1 :=
    (norm_sub_le ..).trans (add_le_add (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb _)
      (norm_yangianCutoff _ _))
  rw [← sub_smul,map_smul,inner_smul_right,norm_mul,mul_left_comm]
  exact (mul_le_mul he ((damped_pair p (m := i+1) (by omega) t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le (bandRate_lt_one p).le
      (by omega : n ≤ i+1)) hc.le)) (by positivity) (by positivity)).trans_eq (by ring)

end Hubbard.Line.Overlap

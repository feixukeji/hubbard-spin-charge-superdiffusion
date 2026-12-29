module

public import Hubbard.LineRingWindowTruncate

/-!
# Comparison at fixed displacement

Inside the central region the same truncated product belongs to one
coherent local family. Outside this region the static bond can cross the
periodic seam. Its two endpoints remain separated from the evolved
central support, so the folded clustering estimate still applies.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable {n r m N : ℕ} {x : ℤ} (p : Model) (q : Channel)

theorem trimmed_product (hr : r+1 ≤ m) (hx : x.natAbs+1 ≤ m) (t : ℝ) :
    LocalAt m (trimmed p q r t * currentAt q x) :=
  ((trimmed_localAt p q r t).mono hr).mul
    (currentAt_localAt q x (by rw [mem_box]; omega) (by rw [mem_box]; omega))

theorem trimmed_mean (r : ℕ) (x : ℤ) (t : ℝ) :
    omega p (trimmed p q r t * currentAt q x) =
      state p (core p q r t * currentOp q x) := by
  rw [← core_eq,currentOp,← ofQuasi_mul,state_ofQuasi]

variable [NeZero n]

theorem near (hn : m+N+1 ≤ n) (h : r+3 ≤ n)
    (hr : r+1 ≤ m) (hx : x.natAbs+1 ≤ m) (t : ℝ) :
    ‖displacement p q n x t - currentCorr p q x t‖ ≤
      8 * light r t + 8 * seamRate p ^ N + 32 * rate p ^ N := by
  have hc := (trimmed_product p q hr hx t).seam_error p (evenSeam_isSeam p (by omega)) hn
  rw [trimmed_mean,Pi.mul_apply,Pi.mul_apply] at hc
  have hnorm : ‖trimmed p q r t m * currentAt q x m‖ ≤ 4 :=
    (norm_mul_le_of_le (norm_trimmed p q r m t) (norm_currentAt q x m)).trans (by norm_num)
  have hs := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (seamRate_pos p).le N)
  have hd := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (rate_pos p).le N)
  have hb := ring_error p q h x t
  rw [lifted_eq q (by omega)] at hb
  have ha := line_error p q r x t
  rw [norm_sub_rev] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hc ha))).trans ?_)
  linarith

theorem ring_tail (hn : r+3 ≤ n) (hx : x ∈ offsets n)
    (hg : r+2+N ≤ x.natAbs) (t : ℝ) :
    ‖displacement p q n x t‖ ≤ 4 * light r t + 8 * seamRate p ^ N := by
  have hs := seam_cluster p (by omega) (evenSeam_isSeam p (n := n) (by omega))
    ((trimmed_localAt p q r t).mem n (by omega))
    (lifted_mem q (r := r+1) (N := N) hx (by omega))
  have hz : seamMean p n (lifted q n x) = 0 := by
    rw [seamMean,← ring_gibbs_even p (by omega) (bond_match q x)]
    exact ring_centered p q _ _
  change ‖seamMean p n (trimmed p q r t n * lifted q n x) -
    seamMean p n (trimmed p q r t n) * seamMean p n (lifted q n x)‖ ≤ _ at hs
  rw [hz,mul_zero,sub_zero] at hs
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (ring_error p q hn x t) (hs.trans ?_))
  rw [mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (mul_le_mul_of_nonneg_left (norm_trimmed p q r n t) (by norm_num))
      (norm_ringCurrent q _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num))
    (pow_nonneg (seamRate_pos p).le _)

theorem compare (hn : 3*r+3 ≤ n) (hx : x ∈ offsets n) (t : ℝ) :
    ‖displacement p q n x t - currentCorr p q x t‖ ≤
      8 * light r t + 8 * seamRate p ^ r + 32 * rate p ^ r := by
  by_cases h : r+2+r ≤ x.natAbs
  · refine (norm_sub_le _ _).trans ((add_le_add (ring_tail p q (by omega) hx h t)
      (line_tail p q h t)).trans ?_)
    linarith [pow_nonneg (rate_pos p).le r]
  · exact near p q (m := 2*r+2) (by omega) (by omega) (by omega) (by omega) t

end Hubbard.Line.RingWindow

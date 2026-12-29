module

public import Hubbard.LineMomentumIntegral

/-!
# Momentum dependence of the integrated current on the infinite chain

In the common centred Gibbs space a single step changes the discrepancy
from zero momentum by at most a multiple of the momentum times one plus
the maximal integrated current. Iterating costs at most twice the elapsed
time on observation scales of length at least one.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Hubbard.Line.GNS

variable (p : Model) (q : Channel) (k : ℝ)

def origin := fiber p k (ket p (currentOp q 0))

def trajectory (s : ℝ) := fiber p k (run p s (ket p (currentOp q 0)))

theorem continuous_trajectory : Continuous (trajectory p q k) :=
  continuous_fiber_run p k (currentOp_mem q 0)

theorem trajectory_eq (s : ℝ) : trajectory p q k s = action p k s (origin p q k) :=
  (action_fiber p k (summable_F_norm p (currentOp_mem q 0)) s).symm

theorem trajectory_shift (s t : ℝ) : trajectory p q k (s+t) =
    action p k s (trajectory p q k t) := by
  rw [trajectory_eq, trajectory_eq, action_add]

def J (t : ℝ) := integrated (trajectory p q k) t

theorem J_zero : J p q k 0 = 0 := integrated_zero

theorem norm_J (t : ℝ) :
    ‖J p q k t‖ = ‖integrated (fun s => modeFlow p k s (currentMode p q k)) t‖ :=
  norm_integrated_fiber p k (currentOp_mem q 0) t

theorem norm_J_zero (t : ℝ) :
    ‖J p q 0 t‖ = ‖integrated (lineCurrent p q) t‖ := by
  have h : (fun s => modeFlow p 0 s (currentMode p q 0)) = lineCurrent p q := by
    funext s
    simpa only [add_zero, lineCurrent_at_zero, currentMode] using (lineCurrent_shift p q s 0).symm
  rw [norm_J, h]

def W (T : ℝ) := Real.sqrt (Estar (diffusion (lineCurrent p q)) T)

theorem W_nonneg (T : ℝ) : 0 ≤ W p q T := Real.sqrt_nonneg _

theorem W_mono {S T : ℝ} (hS : 0 ≤ S) (hT : S ≤ T) : W p q S ≤ W p q T :=
  Real.sqrt_le_sqrt ((lineCurrent_orbit p q).motion.Estar_mono hS hT)

theorem norm_J_zero_le {t T : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖J p q 0 t‖ ≤ W p q T := by
  have h := Real.sqrt_le_sqrt ((lineCurrent_orbit p q).motion.le_Estar ht.1 ht.2)
  rw [tD_diffusion, Real.sqrt_sq (norm_nonneg _)] at h
  rw [norm_J_zero]
  exact h

theorem J_add (s t : ℝ) :
    J p q k (s+t) = J p q k s + action p k s (J p q k t) := by
  unfold J integrated
  have hc := continuous_trajectory p q k
  rw [← (action p k s).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
  simp_rw [← trajectory_shift]
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

theorem action_diff {s : ℝ} (hs : |s| ≤ 1) (u v : Space p) :
    ‖action p k s u - action p 0 s v‖ ≤ ‖u-v‖ + modulus p * |k| * ‖v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (action p k s v) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub, norm_action]
    exact norm_F_le p 0 _
  · simpa only [sub_zero] using short_lipschitz p k 0 hs v

def currentModulus :=
  2 * (∑' i : ℤ, |(i:ℝ)| * ‖F p i (ket p (currentOp q 0))‖) + modulus p * ‖origin p q 0‖

theorem currentModulus_nonneg : 0 ≤ currentModulus p q :=
  add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity))
    (mul_nonneg (modulus_nonneg p) (norm_nonneg _))

theorem trajectory_diff {s : ℝ} (hs : |s| ≤ 1) :
    ‖trajectory p q k s - trajectory p q 0 s‖ ≤ currentModulus p q * |k| := by
  rw [trajectory_eq, trajectory_eq]
  apply (action_diff p k hs _ _).trans
  have h := fiber_local_lipschitz p k 0 (currentOp_mem q 0)
  rw [sub_zero] at h
  refine (add_le_add_left h _).trans_eq ?_
  rw [currentModulus]
  ring

theorem J_short {s : ℝ} (hs : |s| ≤ 1) :
    ‖J p q k s - J p q 0 s‖ ≤ currentModulus p q * |k| := by
  unfold J integrated
  rw [← intervalIntegral.integral_sub ((continuous_trajectory p q k).intervalIntegrable 0 s)
    ((continuous_trajectory p q 0).intervalIntegrable 0 s)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => trajectory_diff p q k ((abs_interval ht).trans hs))).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_right (mul_nonneg (currentModulus_nonneg p q) (abs_nonneg _)) hs

def stepCost (T : ℝ) := (currentModulus p q + modulus p * W p q T) * |k|

theorem stepCost_nonneg (T : ℝ) : 0 ≤ stepCost p q k T :=
  mul_nonneg (add_nonneg (currentModulus_nonneg p q)
    (mul_nonneg (modulus_nonneg p) (W_nonneg p q T))) (abs_nonneg _)

theorem J_step {s t T : ℝ} (hs : |s| ≤ 1) (ht : t ∈ Set.Icc 0 T) :
    ‖J p q k (s+t) - J p q 0 (s+t)‖ ≤ ‖J p q k t - J p q 0 t‖ + stepCost p q k T := by
  rw [J_add, J_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (J_short p q k hs)
    (action_diff p k hs _ _)).trans ?_)
  have hw := mul_le_mul_of_nonneg_left (norm_J_zero_le p q ht)
    (mul_nonneg (modulus_nonneg p) (abs_nonneg k))
  unfold stepCost
  linarith

theorem J_steps {T : ℝ} (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hn : t ≤ n) :
    ‖J p q k t - J p q 0 t‖ ≤ n * stepCost p q k T := by
  induction n generalizing t with
  | zero =>
    have he : t = 0 := le_antisymm (by simpa only [Nat.cast_zero] using hn) ht.1
    simp [he, J_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases he : t ≤ 1
    · have h : |t| ≤ 1 := by rwa [abs_of_nonneg ht.1]
      have hh := J_step p q k h (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩)
      rw [add_zero, J_zero, J_zero, sub_self, norm_zero, zero_add] at hh
      exact hh.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (stepCost_nonneg _ _ _ _)))
    have hu : t-1 ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have hh := J_step p q k (show |(1:ℝ)| ≤ 1 by norm_num) hu
    rw [show 1+(t-1) = t by ring] at hh
    exact hh.trans (add_le_add_left (ih hu (by push_cast at hn; linarith)) _)

theorem J_diff {T t : ℝ} (hT : 1 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    ‖J p q k t - J p q 0 t‖ ≤ 2*T * stepCost p q k T := by
  refine (J_steps p q k ⌈T⌉₊ ht (ht.2.trans (Nat.le_ceil T))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (stepCost_nonneg p q k T)
  linarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith)]

theorem currentMode_bound {T t : ℝ} (hT : 1 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    ‖integrated (fun s => modeFlow p k s (currentMode p q k)) t‖ ≤
      2*T * ((currentModulus p q + modulus p * W p q T) * |k|) + W p q T := by
  rw [← norm_J]
  exact (norm_le_norm_sub_add _ (J p q 0 t)).trans
    (add_le_add (J_diff p q k hT ht) (norm_J_zero_le p q ht))

end Hubbard.Line.GNS

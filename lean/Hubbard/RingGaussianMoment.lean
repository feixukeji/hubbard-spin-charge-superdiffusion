module

public import Hubbard.RingGaussianVariance
public import Hubbard.RingGaussianBound

/-!
# The magnetization moments on even periodic Hubbard chains

The finite Gibbs moments of M³ / √(χL) approach the integrals under the
standard normal measure. All constants below depend on the model and the
fixed moment order. The susceptibility is that of the infinite chain.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.Gaussian
open RingWindow

variable (p : Model) {n L : ℕ}

def normalizedSpin (L : ℕ) : Chain.Space L :=
  ((Real.sqrt (susceptibility p .spin * L):ℂ)⁻¹) • totalSpin L

theorem moment_eq (L k : ℕ) :
    ringExpect p (normalizedSpin p L ^ k) =
      ((Real.sqrt (susceptibility p .spin * L):ℂ)⁻¹)^k * ringExpect p (totalSpin L^k) := by
  simp only [normalizedSpin,smul_pow,ringExpect,Thermal.gibbs,mul_smul_comm,
    Matrix.trace_smul,smul_eq_mul,mul_div_assoc]

theorem odd_zero (hh : p.h = 0) (L k : ℕ) :
    ringExpect p (normalizedSpin p L ^ (2*k+1)) = 0 := by
  rw [moment_eq,total_odd p hh,mul_zero]

def evenCost : ℕ → ℝ
  | 0 => 0
  | k+1 => ringMomentCost p 0 2 (2*k+2) + ((2*k+1:ℕ):ℝ) *
      (cost p * ringMomentCost p 0 2 (2*k) + susceptibility p .spin * evenCost k)

theorem evenCost_nonneg (k : ℕ) : 0 ≤ evenCost p k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [evenCost]
    exact add_nonneg (ringMomentCost_nonneg p (by norm_num) _ _) (mul_nonneg
      (Nat.cast_nonneg _) (add_nonneg
        (mul_nonneg (cost_pos p).le (ringMomentCost_nonneg p (by norm_num) _ _))
        (mul_nonneg (susceptibility_pos p .spin).le ih)))

theorem raw_error (hh : p.h = 0) (hn : 8 ≤ n) (k : ℕ) :
    ((2*n:ℕ):ℝ) * ‖ringExpect p (totalSpin (2*n) ^ (2*k)) -
      (pairing k:ℂ) * (((2*n:ℕ):ℂ)*(susceptibility p .spin:ℂ))^k‖ ≤
      evenCost p k * ((2*n:ℕ):ℝ)^k := by
  let _ : NeZero n := ⟨by omega⟩
  have h := spin_family p hh n
  have hz : ‖((2*n:ℕ):ℂ)*(susceptibility p .spin:ℂ)‖ =
      ((2*n:ℕ):ℝ) * susceptibility p .spin := by
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg
      (susceptibility_pos p .spin).le]
  induction k with
  | zero => simp [pairing,ringExpect_unit,evenCost]
  | succ k ih =>
    have hx := ring_pair_remainder p (NeZero.pos n) h (2*k)
    dsimp only at hx
    rw [spin_sum,show (2*k+1)/2 = k by omega] at hx
    have hw := ring_moment_bound p (NeZero.pos n) h (2*k)
    rw [spin_sum,show 2*k/2 = k by omega] at hw
    rw [Nat.mul_succ,pairing,evenCost]
    exact pairing_step (Nat.cast_nonneg _) (susceptibility_pos p .spin).le (cost_pos p).le
      hz hx (variance_error p hh hn) hw ih

theorem even_error (hh : p.h = 0) (hn : 8 ≤ n) (k : ℕ) :
    ‖ringExpect p (normalizedSpin p (2*n) ^ (2*k)) - (pairing k:ℂ)‖ ≤
      evenCost p k / susceptibility p .spin^k / ((2*n:ℕ):ℝ) := by
  rw [moment_eq]
  have hL : 0 < ((2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*n by omega)
  simpa only [Complex.ofReal_natCast] using
    normalized_bound (X := ringExpect p (totalSpin (2*n) ^ (2*k)))
      (a := pairing k) (k := k) (E := evenCost p k) hL (susceptibility_pos p .spin)
      (by simpa only [Complex.ofReal_natCast] using raw_error p hh hn k)

def errorCost (k : ℕ) := evenCost p (k/2) / susceptibility p .spin^(k/2)

theorem moment_error (hh : p.h = 0) (hn : 8 ≤ n) (k : ℕ) :
    ‖ringExpect p (normalizedSpin p (2*n) ^ k) - (standardMoment k:ℂ)‖ ≤
      errorCost p k / ((2*n:ℕ):ℝ) := by
  rcases Nat.even_or_odd k with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [← two_mul,standardMoment_even,Complex.ofReal_natCast,errorCost,
      show 2*m/2 = m by omega]
    exact even_error p hh hn m
  · rw [standardMoment_odd,Complex.ofReal_zero,odd_zero p hh,sub_zero,norm_zero,errorCost]
    exact div_nonneg (div_nonneg (evenCost_nonneg p _)
      (pow_nonneg (susceptibility_pos p .spin).le _)) (Nat.cast_nonneg _)

theorem moment_tendsto (hh : p.h = 0) (k : ℕ) :
    Tendsto (fun n : ℕ => ringExpect p (normalizedSpin p (2*n) ^ k)) atTop
      (𝓝 (standardMoment k:ℂ)) := by
  have hl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono (fun n hn => by omega)
  have ht : Tendsto (fun n : ℕ => errorCost p k / ((2*n:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (8:ℕ),ht.eventually (gt_mem_nhds hε)] with n hn hb
  rw [dist_eq_norm]
  exact (moment_error p hh hn k).trans_lt hb

theorem fourth_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖ringExpect p (normalizedSpin p (2*n)^4) - 3‖ ≤ errorCost p 4 / ((2*n:ℕ):ℝ) := by
  have he : standardMoment 4 = 3 := by
    simpa [pairing] using standardMoment_even 2
  simpa only [he,Complex.ofReal_ofNat] using moment_error p hh hn 4

theorem sixth_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖ringExpect p (normalizedSpin p (2*n)^6) - 15‖ ≤ errorCost p 6 / ((2*n:ℕ):ℝ) := by
  have he : standardMoment 6 = 15 := by
    simpa [pairing] using standardMoment_even 3
  simpa only [he,Complex.ofReal_ofNat] using moment_error p hh hn 6

end Hubbard.Line.Gaussian

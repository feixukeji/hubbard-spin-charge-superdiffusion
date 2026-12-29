module

public import Hubbard.TraceContractLp

/-!
# Random remainder in the logarithm approximation

The reference variable lies inside the cap almost surely. The second
variable need only be close to the reference in the high moment norm.
The contraction in `L^(8d)` controls the `d`-th power in `L^8` even on
paths where the substituted argument exceeds the cap.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceLog

namespace Contract

theorem one_le_cap (N : ℕ) : 1 ≤ cap N :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem logDegree_pos (N : ℕ) : 0 < logDegree N :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

variable {N : ℕ}

theorem cap_le_exp (hN : 2 ≤ N) : cap N ≤ Real.exp (6 * (N:ℝ)) := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₁ : 1 ≤ Real.exp (4 * (N:ℝ)) := Real.one_le_exp (by positivity)
  have h₂ : 5 ≤ Real.exp (2 * (N:ℝ)) := by linarith [Real.add_one_le_exp (2 * (N:ℝ))]
  have he : Real.exp (2 * (N:ℝ)) ^ 2 = Real.exp (4 * (N:ℝ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [cap, mul_pow, he]
  calc
    _ ≤ 5 * Real.exp (4 * (N:ℝ)) := by linarith
    _ ≤ Real.exp (2 * (N:ℝ)) * Real.exp (4 * (N:ℝ)) :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem three_cap_le_exp (hN : 2 ≤ N) : 3 * cap N ≤ Real.exp (8 * (N:ℝ)) := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h : 3 ≤ Real.exp (2 * (N:ℝ)) := by linarith [Real.add_one_le_exp (2 * (N:ℝ))]
  refine (mul_le_mul h (cap_le_exp hN) (zero_le_one.trans (one_le_cap N))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The degree is large enough to exploit a gap of `1/(2*cap N)`. -/
theorem degree_gap (hN : 2 ≤ N) :
    20 * (N:ℝ) * (2 * cap N) ≤ (logDegree N : ℝ) := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h : 40 * (N:ℝ) ≤ Real.exp (4 * (N:ℝ)) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 3)
    norm_num [Nat.factorial]
    have hsq : 4 ≤ (N:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) N)]
  calc
    _ = 40 * (N:ℝ) * cap N := by ring
    _ ≤ Real.exp (4 * (N:ℝ)) * Real.exp (6 * (N:ℝ)) :=
      mul_le_mul h (cap_le_exp hN) (zero_le_one.trans (one_le_cap N)) (Real.exp_pos _).le
    _ = Real.exp (10 * (N:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Nat.le_ceil _

theorem power_decay (hN : 2 ≤ N) {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ 1 - 1/(2*cap N)) :
    u ^ logDegree N ≤ Real.exp (-20 * (N:ℝ)) := by
  have hk := zero_lt_one.trans_le (one_le_cap N)
  have he : u ≤ Real.exp (-(1/(2*cap N))) :=
    hb.trans ((by linarith : 1 - 1/(2*cap N) ≤ -(1/(2*cap N)) + 1).trans
      (Real.add_one_le_exp _))
  refine (pow_le_pow_left₀ hu he (logDegree N)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, ← mul_div_assoc, mul_one, neg_mul, neg_le_neg_iff]
  exact (le_div_iff₀ (by positivity)).mpr (degree_gap hN)

theorem perturbation_le_half (hN : 2 ≤ N) :
    Real.exp (-30 * (N:ℝ)) * (2 * Real.exp (2 * (N:ℝ)) +
      (2 * Real.exp (2 * (N:ℝ)) + Real.exp (-30 * (N:ℝ)))) ≤ 1/2 := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have h : Real.exp (-30 * (N:ℝ)) ≤ Real.exp (2 * (N:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he : 10 ≤ Real.exp (28 * (N:ℝ)) := by linarith [Real.add_one_le_exp (28 * (N:ℝ))]
  calc
    _ ≤ Real.exp (-30 * (N:ℝ)) * (5 * Real.exp (2 * (N:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 5 / Real.exp (28 * (N:ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add, show -30 * (N:ℝ) + 2 * N = -(28 * N) by ring,
        Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

theorem high_moment_contract (hN : 2 ≤ N) (Z T : Ω → ℂ)
    (hZ : MemLp Z (↑(16 * logDegree N) : ℝ≥0∞) prob)
    (hT : MemLp T (↑(16 * logDegree N) : ℝ≥0∞) prob)
    (hb : ∀ᵐ ω ∂prob, ‖Z ω‖ ≤ 2 * Real.exp (2 * (N:ℝ)))
    (he : lpNorm (fun ω => Z ω - T ω) (↑(16 * logDegree N) : ℝ≥0∞) prob ≤
      Real.exp (-30 * (N:ℝ))) :
    MemLp (fun ω => 1 - argument (T ω) / cap N) (↑(8 * logDegree N) : ℝ≥0∞) prob ∧
    lpNorm (fun ω => 1 - argument (T ω) / cap N) (↑(8 * logDegree N) : ℝ≥0∞) prob ≤
      1 - 1 / (2 * cap N) := by
  have hd := logDegree_pos N
  have hp : 1 ≤ (↑(8 * logDegree N) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 8 * logDegree N by omega)
  have h2 : 2 * (↑(8 * logDegree N) : ℝ≥0∞) = ↑(16 * logDegree N) := by
    rw [show 16 * logDegree N = 2 * (8 * logDegree N) by omega, Nat.cast_mul 2, Nat.cast_ofNat]
  have hb' : ∀ᵐ ω ∂prob, argument (Z ω) ≤ cap N :=
    hb.mono fun ω hω => add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hω 2)
  refine argument_contract (one_le_cap N) hp (by rwa [h2]) (by rwa [h2]) hb' ?_
  rw [h2]
  have hz := lpNorm_le_of_ae_bound hZ (by positivity : 0 ≤ 2 * Real.exp (2 * (N:ℝ))) hb
  have hp' : 1 ≤ (↑(16 * logDegree N) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 16 * logDegree N by omega)
  have ht := (lpNorm_le_lpNorm_add_lpNorm_sub (f := T) hZ hp').trans (add_le_add hz he)
  exact (mul_le_mul he (add_le_add hz ht) (add_nonneg lpNorm_nonneg lpNorm_nonneg)
    (Real.exp_pos _).le).trans (perturbation_le_half hN)

end Contract

/-- Both parts of the random logarithm remainder in `L^8`. Here `d` is
the degree of the outer logarithm polynomial. -/
theorem log_contract (N : ℕ) (hN : 2 ≤ N) (Z T : Ω → ℂ)
    (hZ : MemLp Z (↑(16 * logDegree N) : ℝ≥0∞) prob)
    (hT : MemLp T (↑(16 * logDegree N) : ℝ≥0∞) prob)
    (hb : ∀ᵐ ω ∂prob, ‖Z ω‖ ≤ 2 * Real.exp (2 * (N:ℝ)))
    (he : lpNorm (fun ω => Z ω - T ω) (↑(16 * logDegree N) : ℝ≥0∞) prob ≤
      Real.exp (-30 * (N:ℝ))) :
    let K := cap N
    let d := logDegree N
    let A := fun ω => argument (T ω)
    let R := fun ω => |1 - A ω / K|^d
    MemLp R 8 prob ∧ lpNorm R 8 prob ≤ Real.exp (-20 * (N:ℝ)) ∧
    MemLp (fun ω => K + A ω) 8 prob ∧
    lpNorm (fun ω => K + A ω) 8 prob ≤ Real.exp (8 * (N:ℝ)) := by
  obtain ⟨hm, h⟩ := Contract.high_moment_contract hN Z T hZ hT hb he
  have hd := Contract.logDegree_pos N
  have hk := zero_lt_one.trans_le (Contract.one_le_cap N)
  have hp : (8:ℝ≥0∞) ≤ ↑(8 * logDegree N) := by
    exact_mod_cast (show 8 ≤ 8 * logDegree N by omega)
  obtain ⟨hm', h'⟩ := Contract.prefactor hk hp hm
    (h.trans (sub_le_self _ (by positivity)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm h
  obtain ⟨hr, hr'⟩ := Contract.lpNorm_abs_pow hd hm
  exact ⟨hr, hr'.trans_le (Contract.power_decay hN lpNorm_nonneg h), hm',
    h'.trans (Contract.three_cap_le_exp hN)⟩

end Hubbard.TraceSystem

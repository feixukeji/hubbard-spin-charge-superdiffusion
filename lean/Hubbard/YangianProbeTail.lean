module

public import Hubbard.YangianProbeCluster

/-!
# A summable majorant uniform in the physical chain length

Use one power of the common decay ratio to absorb the integer rounding.
Both the displacement from the current and the separation of the spin
pair have independent geometric tails.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock Yangian Spin

variable (p : Model) {L N : ℕ} {x y z : ℤ}

lemma open_JC_cluster (hx : probeFits L 0 x) (hy : y ∈ openSites L) (hz : z ∈ openSites L)
    (hyz : y < z) (hN : 1 ≤ N) (hg : 8*(N:ℤ) ≤ z-y + |y-x|) :
    ‖expect p L (openSites L) (currentAt .spin x L * CAt y z L)‖ ≤ 8 * rate p ^ N := by
  have h (s t : Spin) := open_JSS_cluster p hx hy hz hyz s t hN hg
  have he (A B : Mat L) : expect p L (openSites L) ((Complex.I/2) • (A-B)) =
      (Complex.I/2) * (expect p L (openSites L) A - expect p L (openSites L) B) := by
    simp only [expect, Thermal.gibbs, mul_smul_comm, mul_sub, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul, mul_div_assoc, sub_div]
  rw [CAt,C3,cross,mul_smul_comm,mul_sub,he,norm_mul,norm_div,Complex.norm_I,
    Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h up down) (h down up))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem probeTerm_cluster (L i : ℕ) (x z : ℤ) :
    ‖probeTerm p L i x z‖ ≤ 8 * rate p ^ ((i+z.natAbs)/8) := by
  have hp := rate_pos p
  let n := (i+z.natAbs)/8
  have hn : 8*n ≤ i+z.natAbs := by unfold n; omega
  change _ ≤ 8 * rate p ^ n
  rcases Nat.eq_zero_or_pos n with hn'|hn'
  · rw [hn',pow_zero,mul_one]
    exact (norm_probeTerm p i L x z).trans (by norm_num)
  rw [probeTerm, openProbe, openProbe]
  split
  · rename_i hx
    split
    · rename_i hy
      change ‖expect p L (openSites L) (currentAt .spin x L * boxProbe i (x+z) L)‖ ≤ _
      cases i with
      | zero => exact open_JJ_cluster p hx hy hn' (by omega)
      | succ i =>
        rw [probeFits, width_succ] at hy
        apply open_JC_cluster p hx hy.1 hy.2 (by omega) hn'
        rw [abs_eq_max_neg]
        omega
    · simp only [mul_zero,expect,Thermal.gibbs,Matrix.trace_zero,zero_div,norm_zero]
      positivity
  · simp only [zero_mul,expect,Thermal.gibbs,mul_zero,Matrix.trace_zero,zero_div,norm_zero]
    positivity

theorem probeTerm_tail (L i : ℕ) (x z : ℤ) :
    ‖probeTerm p L i x z‖ ≤ bandRate p ^ i * bandRate p ^ z.natAbs * (8 / rate p) := by
  have hp := rate_pos p
  let n := (i+z.natAbs)/8
  have h : rate p ^ (n+1) ≤ bandRate p ^ i * bandRate p ^ z.natAbs := by
    rw [← pow_add]
    exact (rate_le_bandRate p _).trans (pow_le_pow_of_le_one
      (bandRate_pos p).le (bandRate_lt_one p).le (by unfold n; omega))
  refine (probeTerm_cluster p L i x z).trans ?_
  change 8 * rate p ^ n ≤ _
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_assoc, ← pow_succ, mul_comm _ (8:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem probeAverage_tail (L i : ℕ) (z : ℤ) :
    ‖probeAverage p L i z‖ ≤ bandRate p ^ i * bandRate p ^ z.natAbs * (8 / rate p) := by
  have hp := rate_pos p
  have hb := bandRate_pos p
  rcases Nat.eq_zero_or_pos L with h|h
  · rw [probeAverage,h,Nat.cast_zero,div_zero,norm_zero]
    positivity
  rw [probeAverage,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
    probeTerm_tail p L i (openPos a) z).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem probeAverage_row_bound (L i : ℕ) :
    ‖∑' z : ℤ, probeAverage p L i z‖ ≤ bandRate p ^ i * bandMass p * (8 / rate p) := by
  have h := band_sum p (r := i) (f := probeAverage p L i)
    (M := 8 / rate p) (by simpa only [Int.natAbs_natCast] using probeAverage_tail p L i)
  exact (norm_tsum_le_tsum_norm h.1.norm).trans h.2

end Hubbard.Line

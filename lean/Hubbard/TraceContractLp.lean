module

public import Hubbard.TraceLogPlane
public import Hubbard.TraceInterpValue

/-!
# Lᵖ estimates for the logarithm argument

The difference of the arguments factors into a difference and a sum of
norms. Hölder's inequality with exponents `2p, 2p` permits the second
input to be unbounded. Only the reference input needs a pointwise bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Hubbard.TraceSystem.Contract
open TraceBrownian TraceLog

variable {p q r : ℝ≥0∞}

theorem holder_double (p : ℝ≥0∞) : ENNReal.HolderTriple (2*p) (2*p) p := by
  constructor
  rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by finiteness)),
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem lpNorm_mul_le {f g : Ω → ℝ} (hf : MemLp f p prob) (hg : MemLp g q prob)
    [ENNReal.HolderTriple p q r] :
    lpNorm (fun ω => f ω * g ω) r prob ≤ lpNorm f p prob * lpNorm g q prob := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h

theorem lpNorm_le_of_ae_bound {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f p prob) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂prob, ‖f ω‖ ≤ c) :
    lpNorm f p prob ≤ c := by
  have h := eLpNorm_le_of_ae_bound (p := p) hf.aestronglyMeasurable hb
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hc)

theorem lpNorm_le_exponent {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f p prob) (hqp : q ≤ p) : lpNorm f q prob ≤ lpNorm f p prob :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hqp)

theorem lpNorm_abs_pow {f : Ω → ℝ} {d : ℕ} (hd : 0 < d)
    (hf : MemLp f (p * d) prob) :
    MemLp (fun ω => |f ω|^d) p prob ∧
      lpNorm (fun ω => |f ω|^d) p prob = (lpNorm f (p * d) prob)^d := by
  have he : eLpNorm (fun ω => |f ω|^d) p prob = (eLpNorm f (p * d) prob)^d := by
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, ENNReal.ofReal_natCast, ENNReal.rpow_natCast]
      using eLpNorm_norm_rpow (p := p) f hf.aestronglyMeasurable (by exact_mod_cast hd : 0 < (d:ℝ))
  constructor
  · rw [memLp_iff, he]
    exact ENNReal.pow_lt_top hf.eLpNorm_lt_top
  · rw [← toReal_eLpNorm, he, ENNReal.toReal_pow, toReal_eLpNorm]

variable {Z T : Ω → ℂ}

theorem argument_sub (hp : 1 ≤ p) (hZ : MemLp Z (2*p) prob) (hT : MemLp T (2*p) prob) :
    MemLp (fun ω => argument (Z ω) - argument (T ω)) p prob ∧
    lpNorm (fun ω => argument (Z ω) - argument (T ω)) p prob ≤
      lpNorm (Z-T) (2*p) prob * (lpNorm Z (2*p) prob + lpNorm T (2*p) prob) := by
  let _ := holder_double p
  have hp' : 1 ≤ 2*p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  let a := fun ω => ‖Z ω‖
  let b := fun ω => ‖T ω‖
  have ha : MemLp a (2*p) prob := hZ.norm
  have hb : MemLp b (2*p) prob := hT.norm
  have hsub : lpNorm (a-b) (2*p) prob ≤ lpNorm (Z-T) (2*p) prob := by
    refine ENNReal.toReal_mono (hZ.sub hT).eLpNorm_ne_top
      (eLpNorm_mono_ae (ha.sub hb).aestronglyMeasurable (ae_of_all _ fun ω => ?_))
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le (Z ω) (T ω)
  have hadd : lpNorm (a+b) (2*p) prob ≤ lpNorm Z (2*p) prob + lpNorm T (2*p) prob := by
    refine (lpNorm_add_le ha hp').trans_eq ?_
    rw [lpNorm_norm hZ.aestronglyMeasurable, lpNorm_norm hT.aestronglyMeasurable]
  have he : (fun ω => argument (Z ω) - argument (T ω)) =
      fun ω => (a-b) ω * (a+b) ω := by
    funext ω
    simp only [argument, a, b, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact ⟨(ha.sub hb).fun_mul (ha.add hb),
    (lpNorm_mul_le (ha.sub hb) (ha.add hb)).trans
      (mul_le_mul hsub hadd lpNorm_nonneg lpNorm_nonneg)⟩

/-- The bounded reference has a uniform gap `1/K` from the unit norm. -/
theorem reference {K : ℝ} (hK : 1 ≤ K) (hZ : MemLp Z (2*p) prob)
    (hb : ∀ᵐ ω ∂prob, argument (Z ω) ≤ K) :
    MemLp (fun ω => 1 - argument (Z ω) / K) p prob ∧
      lpNorm (fun ω => 1 - argument (Z ω) / K) p prob ≤ 1 - 1/K := by
  let _ := holder_double p
  have ha : MemLp (fun ω => argument (Z ω)) p prob := by
    simp only [argument, sq]
    exact (memLp_const _).add (hZ.norm.fun_mul hZ.norm)
  have hm : MemLp (fun ω => 1 - argument (Z ω) / K) p prob := by
    simp only [div_eq_mul_inv]
    exact (memLp_const _).sub (ha.mul_const _)
  have hk := zero_lt_one.trans_le hK
  refine ⟨hm, lpNorm_le_of_ae_bound hm (sub_nonneg.mpr ((div_le_one hk).mpr hK)) ?_⟩
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hk).mpr hω))]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (one_le_argument _) hk.le) _

theorem argument_contract {K : ℝ} (hK : 1 ≤ K) (hp : 1 ≤ p)
    (hZ : MemLp Z (2*p) prob) (hT : MemLp T (2*p) prob)
    (hb : ∀ᵐ ω ∂prob, argument (Z ω) ≤ K)
    (he : lpNorm (Z-T) (2*p) prob * (lpNorm Z (2*p) prob + lpNorm T (2*p) prob) ≤ 1/2) :
    MemLp (fun ω => 1 - argument (T ω) / K) p prob ∧
      lpNorm (fun ω => 1 - argument (T ω) / K) p prob ≤ 1 - 1/(2*K) := by
  obtain ⟨hz, hz'⟩ := reference hK hZ hb
  obtain ⟨hd, hd'⟩ := argument_sub hp hZ hT
  have hk := zero_lt_one.trans_le hK
  have hid : (fun ω => 1 - argument (T ω) / K) =
      (fun ω => 1 - argument (Z ω) / K) +
        K⁻¹ • (fun ω => argument (Z ω) - argument (T ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  refine ⟨hz.add (hd.const_smul _), (lpNorm_add_le hz hp).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
  refine (add_le_add hz' (mul_le_mul_of_nonneg_left (hd'.trans he) (by positivity : 0 ≤ K⁻¹))).trans_eq ?_
  ring

/-- Recover the prefactor from the same contraction by `K + A = 2K - K(1 - A/K)`. -/
theorem prefactor {K : ℝ} (hK : 0 < K) (hp : 8 ≤ p)
    (hm : MemLp (fun ω => 1 - argument (T ω) / K) p prob)
    (h : lpNorm (fun ω => 1 - argument (T ω) / K) p prob ≤ 1) :
    MemLp (fun ω => K + argument (T ω)) 8 prob ∧
      lpNorm (fun ω => K + argument (T ω)) 8 prob ≤ 3*K := by
  have he : (fun ω => K + argument (T ω)) =
      (fun _ => 2*K) - K • (fun ω => 1 - argument (T ω) / K) := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hc : MemLp (fun _ : Ω => 2*K) 8 prob := memLp_const _
  rw [he]
  refine ⟨hc.sub ((hm.mono_exponent hp).const_smul _), (lpNorm_sub_le hc (by norm_num)).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hK]
  have hc' := lpNorm_le_of_ae_bound hc (by positivity : 0 ≤ 2*K)
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs, abs_of_pos (by positivity)])
  refine (add_le_add hc' (mul_le_mul_of_nonneg_left ((lpNorm_le_exponent hm hp).trans h) hK.le)).trans_eq ?_
  ring

end Hubbard.TraceSystem.Contract

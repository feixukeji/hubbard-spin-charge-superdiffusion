module

public import Hubbard.SphereStretch

/-! # Marked log-length moment at a fixed initial row -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
namespace Hubbard.Sphere
open TraceBrownian TraceSystem

def hermite (ω : Ω) := m ω ^ 2 - 1

theorem memLp_hermite : MemLp hermite 2 prob := by
  let _ := TraceLp.four
  rw [show hermite = m*m - fun _ => 1 from funext fun ω => by simp [hermite,sq]]
  exact ((memLp_m (p := 4) (by finiteness)).mul
    (memLp_m (p := 4) (by finiteness)) (r := 2)).sub (memLp_const _)

theorem integral_hermite : (∫ ω, hermite ω ∂prob) = 0 := by
  have hi : Integrable (fun ω => m ω * m ω) prob := (memLp_m (p := 2) (by finiteness)).integrable_mul
    (memLp_m (p := 2) (by finiteness))
  have hw : (∫ ω, m ω*m ω ∂prob) = 1 := by simpa [m] using W_pair 2 2
  simp only [hermite,sq]
  rw [integral_sub hi (integrable_const _),hw]
  simp [measureReal_def]

def markedStretch (r : ℝ) := ∫ ω, hermite ω * stretch (flow r 1 ω) ∂prob

theorem memLp_stretch (r : ℝ) :
    MemLp (fun ω => stretch (flow r 1 ω)) 2 prob := by
  have h := (evolves_lengthLog (fun _ : Unit => r) () e₀_ne).mem zero_le_one (le_refl 1)
  norm_num at h
  exact h

theorem mixed_error {r : ℝ} (hr : 1 ≤ r) :
    |markedStretch r - 1/3| ≤ ((∫ ω, |m ω| ∂prob)+1) / r := by
  let R := fun _ : Unit => r
  let A := fun ω => Mixed.N (state R 1 ω)
  have hp := zero_lt_one.trans_le hr
  have ha : ∀ᵐ ω ∂prob, |A ω| ≤ 1 :=
    (ae_unit_dir () e₀ R e₀_ne zero_le_one).mono fun _ h => unit_entry h 2
  have hm := (memLp_m (p := 2) (by finiteness)).integrable (by norm_num)
  have hI : Integrable (fun ω => |m ω|) prob := hm.abs
  have h₁ : Integrable (fun ω => hermite ω * stretch (flow r 1 ω)) prob :=
    memLp_hermite.integrable_mul (memLp_stretch r)
  have h₂ := (memLp_hermite.integrable (by norm_num)).mul_const (r^2/2)
  let H := fun ω => hermite ω * stretch (flow r 1 ω) - hermite ω * (r^2/2)
  let F := fun ω => Mixed.corrected r (state R 1 ω)
  have hf : Integrable F prob :=
    (Mixed.evolves_corrected r hp).choose_spec.integrable zero_le_one
  have hh : Integrable H prob := h₁.sub h₂
  have he : (∫ ω, H ω ∂prob) = markedStretch r := by
    unfold H
    rw [integral_sub h₁ h₂,integral_mul_const,integral_hermite,zero_mul,sub_zero]
    rfl
  have hf' : (∫ ω, F ω ∂prob) = 1/3 - 1/(12*r^2) := Mixed.corrected_mean r hp
  have hb (ω) (hw : |A ω| ≤ 1) : |F ω - H ω| ≤ (|m ω|+1/2)/r := by
    have hd : F ω - H ω = (1/(2*r))*(m ω * A ω) - (1/(12*r^2))*A ω^2 := by
      simp [F,H,A,Mixed.corrected,Mixed.mark,Mixed.clock,Mixed.centeredMark,Mixed.L,
        hermite,lengthLog,row,stretch,state,TraceReplica.markTime]
      ring
    rw [hd]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*r)),
      abs_of_pos (by positivity : 0 < 1/(12*r^2)),abs_pow]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hw) (by positivity))
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hw))).trans ?_
    field_simp
    nlinarith [mul_nonneg (abs_nonneg (m ω)) hp.le]
  have hu : |(∫ ω, F ω ∂prob) - (∫ ω, H ω ∂prob)| ≤ ((∫ ω, |m ω| ∂prob)+1/2)/r := by
    rw [← integral_sub hf hh]
    have hi' : Integrable (fun ω => (|m ω|+1/2)/r) prob :=
      (hI.fun_add (integrable_const _)).div_const _
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hf.sub hh).norm hi' (ha.mono hb)).trans_eq ?_)
    rw [integral_div,integral_add hI (integrable_const _)]
    simp [measureReal_def]
  rw [he,hf',abs_sub_comm] at hu
  refine (abs_sub_le _ (1/3-1/(12*r^2)) _).trans ((add_le_add hu le_rfl).trans ?_)
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  field_simp
  linarith

theorem markedStretch_limit : Tendsto markedStretch atTop (𝓝 (1/3)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ h => mixed_error h)
    (tendsto_const_nhds.div_atTop tendsto_id)

end Hubbard.Sphere

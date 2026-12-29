module

public import Hubbard.TraceMeshSquare

/-! # Spectral counter scaling and summable bounds on every Brownian mesh -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceReplica TraceBrownian RingSeries Finset
variable {q N : ℕ}

private def Scaled (z : ℂ) (A B : Matrix (Level q) (Level q) ℂ) : Prop :=
  ∀ i j, z^i.1.val * A i j = z^j.1.val * B i j

private theorem Scaled.one (z : ℂ) : Scaled (q := q) z 1 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

private theorem Scaled.mul {z : ℂ} {A B C E : Matrix (Level q) (Level q) ℂ}
    (h : Scaled z A B) (h' : Scaled z C E) : Scaled z (A*C) (B*E) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,h, mul_assoc,mul_left_comm,h',mul_left_comm]

private theorem scaled_step (z : ℂ) (ξ : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    Scaled z (step (z^2 • D q false ξ) (fun i => z • noise q false i) N x)
      (step (D q false ξ) (noise q false) N x) := by
  intro i j
  have hd : z^i.1.val * (z^2 * D q false ξ i j) = z^j.1.val * D q false ξ i j := by
    by_cases he : i.1.val+2=j.1.val
    · rw [← mul_assoc,← pow_add,he]
    simp [D,he]
  have hv (a) : z^i.1.val * (z * noise q false a i j) = z^j.1.val * noise q false a i j := by
    by_cases he : i.1.val+1=j.1.val
    · rw [← mul_assoc,← pow_succ,he]
    simp [noise,he]
  simp only [step,Matrix.of_apply,affine,Matrix.smul_apply,smul_eq_mul,mul_add,mul_sum]
  rw [Scaled.one z i j,mul_left_comm _ (N:ℂ)⁻¹,hd,mul_left_comm _ (N:ℂ)⁻¹]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm _ (x a:ℂ),hv,mul_left_comm]

theorem mesh_scale (z : ℂ) (q N : ℕ) (ξ : ℝ) (ω : Ω) (i j : Fin 2) :
    E (z^2 • D q false ξ) (fun a => z • noise q false a) N ω (0,i) (readLevel q q j) =
      z^q * E (D q false ξ) (noise q false) N ω (0,i) (readLevel q q j) := by
  have h (l : List (Fin N)) :
      Scaled z (l.map fun x => step (z^2 • D q false ξ)
          (fun a => z • noise q false a) N (inc N x ω)).prod
        (l.map fun x => step (D q false ξ) (noise q false) N (inc N x ω)).prod := by
    induction l with
    | nil => exact Scaled.one z
    | cons x l ih => exact (scaled_step z ξ N _).mul ih
  have ht := h (List.finRange N) (0,i) (readLevel q q j)
  simpa only [E,P,List.ofFn_eq_map,Fin.val_zero,pow_zero,one_mul,readLevel,min_self] using ht

theorem meshCoeff_ae (q : ℕ) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, Tendsto (fun k => meshCoeff (2^k) q ξ ω) atTop (𝓝 (X q ξ ω)) := by
  filter_upwards [ae_tendsto_solution (D q false ξ) (noise q false)] with ω hω
  exact tendsto_finsetSum univ fun i _ => hω (0,i) (readLevel q q i)

theorem meshTrace_ae (z : ℂ) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, Tendsto (fun k => meshTrace (2^k) z ξ ω) atTop (𝓝 (tr z ξ ω)) := by
  filter_upwards [ae_tendsto_solution (spectralD z ξ) (spectralV z)] with ω hω
  exact tendsto_finsetSum univ fun i _ => hω i i

theorem meshCoeff_integrable (hN : 1 ≤ N) (q : ℕ) (ξ : ℝ) :
    Integrable (meshCoeff N q ξ) prob :=
  integrable_finsetSum univ fun i _ =>
    (memLp_E (D q false ξ) (noise q false) N hN (0,i) (readLevel q q i)).integrable (by norm_num)

def meshRadius (R ξ : ℝ) := R * (1 + ‖driftBlock ξ‖)

private theorem mesh_scale_L1 (q : ℕ) (hN : 1 ≤ N) (ξ : ℝ)
    (R : ℝ) (hr : 0 < R) (i : Fin 2) :
    (∫ ω, ‖(R:ℂ)^q * E (D q false ξ) (noise q false) N ω (0,i) (readLevel q q i)‖ ∂prob) ≤
      1 + Real.exp (5*meshRadius R ξ^2+meshRadius R ξ^4) := by
  let A := (R:ℂ)^2 • D q false ξ
  let V := fun a => (R:ℂ) • noise q false a
  have hr' : R ≤ meshRadius R ξ :=
    le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (norm_nonneg _))
  have hd : ‖A‖ ≤ meshRadius R ξ^2 := by
    rw [show A = _ from rfl,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have he : D q false ξ = CounterNorm.shift q 2 ⊗ₖ driftBlock ξ := by
      apply Matrix.ext
      rintro ⟨i,u⟩ ⟨j,v⟩
      rw [Matrix.kronecker_apply]
      simp [D,CounterNorm.shift,ite_mul]
    rw [he,meshRadius,mul_pow]
    exact mul_le_mul_of_nonneg_left ((CounterNorm.norm_shift_block_le ..).trans
      (by nlinarith [norm_nonneg (driftBlock ξ)])) (sq_nonneg _)
  have hv (a) : ‖V a‖ ≤ meshRadius R ξ := by
    unfold V
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (norm_noise_le q _ a)).trans hr'
  simp_rw [← mesh_scale]
  let Y := fun ω => E A V N ω (0,i) (readLevel q q i)
  have hi : MemLp Y 2 prob := memLp_E A V N hN _ _
  have hi₂ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have h : (∫ ω, ‖Y ω‖ ∂prob) ≤ ∫ ω, 1 + ‖Y ω‖^2 ∂prob :=
    integral_mono (hi.integrable (by norm_num)).norm ((integrable_const _).add hi₂)
      (fun ω => by dsimp; nlinarith [sq_nonneg (‖Y ω‖-1)])
  rw [integral_add (integrable_const _) hi₂,integral_const,show prob.real Set.univ = 1 by
    simp [measureReal_def],one_smul] at h
  exact h.trans (add_le_add_right (E_second_bound A V (hr.le.trans hr') hd hv hN _ _) _)

theorem meshCoeff_bound (q : ℕ) (hN : 1 ≤ N) (ξ : ℝ)
    (R : ℝ) (hr : 0 < R) :
    (∫ ω, ‖meshCoeff N q ξ ω‖ ∂prob) ≤
      2 * (1 + Real.exp (5*meshRadius R ξ^2+meshRadius R ξ^4)) / R^q := by
  rw [le_div_iff₀ (by positivity : 0 < R^q),mul_comm,← integral_const_mul]
  have ht (a : ℂ) : R^q * ‖a‖ = ‖(R:ℂ)^q * a‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  simp_rw [ht,meshCoeff,mul_sum]
  have hi (i : Fin 2) (_ : i ∈ univ) :=
    (((memLp_E (D q false ξ) (noise q false) N hN (0,i) (readLevel q q i)).integrable
      (by norm_num)).const_mul ((R:ℂ)^q)).norm
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_finsetSum _ hi) (Filter.Eventually.of_forall fun _ => norm_sum_le ..)).trans ?_
  rw [integral_finsetSum _ hi]
  exact (sum_le_sum (fun i _ => mesh_scale_L1 q hN ξ R hr i)).trans_eq (by simp; ring)

end Hubbard.TraceSystem

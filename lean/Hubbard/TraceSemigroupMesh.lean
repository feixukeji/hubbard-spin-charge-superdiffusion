module

public import Hubbard.TraceSemigroupGrid

/-!
# The joint semigroup law at commensurable times

The two pieces use the same step duration, so the first matrix product
precedes the second one. The mark is the sum of the longitudinal
increments of these very same steps. Refinement by powers of two then
gives the joint law for times `d*h` and `e*h`.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian
open TraceSystem.Split (Grid sum_inc identDistrib_of_ae_limits)

def markTime (t : ℝ) (ω : Ω) := Real.sqrt t * TraceSystem.m ω

@[fun_prop] theorem measurable_markTime (t : ℝ) : Measurable (markTime t) :=
  measurable_const.mul (measurable_W 2 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

def atTime (t : ℝ) (ω : Ω) :=
  solution (t • D) (fun a => Real.sqrt t • V a) ω

@[fun_prop] theorem measurable_atTime (t : ℝ) : Measurable (atTime D V t) :=
  measurable_solution _ _

namespace TimeGrid

def joint (t : ℝ) (ω : Ω) := (atTime D V t ω, markTime t ω)

@[fun_prop] theorem measurable_joint (t : ℝ) : Measurable (joint D V t) :=
  (measurable_atTime D V t).prodMk (measurable_markTime t)

def join (p : (Matrix ι ι ℂ × ℝ) × (Matrix ι ι ℂ × ℝ)) :=
  (p.1.1 * p.2.1, p.1.2 + p.2.2)

omit [DecidableEq ι] in
theorem continuous_join : Continuous (join (ι := ι)) := by unfold join; fun_prop

@[fun_prop] theorem measurable_join : Measurable (join (ι := ι)) := by unfold join; fun_prop

def approx (t : ℝ) (N : ℕ) (ω : Ω) :=
  (E (t • D) (fun a => Real.sqrt t • V a) N ω, Real.sqrt t * ∑ i, inc N i ω 2)

private def read (h : ℝ) {N : ℕ} (x : Grid N) :=
  ((List.ofFn fun i => step (h • D) V 1 (x i)).prod, ∑ i, x i 2)

@[fun_prop] private theorem measurable_read (h : ℝ) {N : ℕ} :
    Measurable (read D V h (N := N)) := by
  refine Measurable.prodMk ?_ (by fun_prop)
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun t _ =>
    (measurable_affine _ _ _ _).comp (measurable_pi_apply t)

omit [Fintype ι] in
private theorem time_step (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) (i : Fin N) :
    step (h • D) V 1 (drive h N ω i) =
      step (((N : ℝ)*h) • D) (fun a => Real.sqrt ((N : ℝ)*h) • V a) N (inc N i ω) := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x y
  simp only [step, Matrix.of_apply, affine, Matrix.smul_apply, Complex.real_smul, drive,
    Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_one, inv_one, one_mul]
  congr 1
  · rw [mul_assoc (N : ℂ), inv_mul_cancel_left₀ hn]
  · exact Finset.sum_congr rfl fun _ _ => by ring

private theorem read_drive (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    read D V h (drive h N ω) = approx D V ((N : ℝ)*h) N ω := by
  simp only [read, time_step D V h hN, approx, E, P, Finset.mul_sum]
  rfl

private theorem read_cut (h : ℝ) (N M : ℕ) (x : Grid (N+M)) :
    join (read D V h (cut N M x).1, read D V h (cut N M x).2) = read D V h x := by
  simp only [join, read, cut, List.ofFn_add, List.prod_append, Fin.sum_univ_add]
  rfl

theorem approx_law {h : ℝ} (hh : 0 ≤ h) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    IdentDistrib (approx D V (((N+M : ℕ) : ℝ)*h) (N+M))
      (fun ω : Ω × Ω => join (approx D V ((N : ℝ)*h) N ω.1,
        approx D V ((M : ℝ)*h) M ω.2)) prob (prob.prod prob) := by
  have hm : Measurable (fun x : Grid N × Grid M => join (read D V h x.1, read D V h x.2)) := by
    fun_prop
  have he := (cut_law hh N M).comp hm
  simp only [Function.comp_def, read_cut, read_drive D V h (by omega : 1 ≤ N+M),
    read_drive D V h hN, read_drive D V h hM] at he
  exact he

variable [Nonempty ι]

theorem ae_tendsto_approx (t : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ ω ∂prob, Tendsto (fun k : ℕ => approx D V t (d*2^k) ω) atTop (𝓝 (joint D V t ω)) := by
  filter_upwards [ae_tendsto_all_refinements (t • D) (fun a => Real.sqrt t • V a),
    B_zero_ae 2, W_ae_eq_B 2 1] with ω hω h₀ h₁
  have he (k : ℕ) : ∑ i, inc (d*2^k) i ω 2 = TraceSystem.m ω := by
    rw [sum_inc _ (by positivity), h₀, sub_zero, TraceSystem.m, h₁]
  simp only [approx, he, joint, markTime]
  exact (hω d hd).prodMk_nhds tendsto_const_nhds

theorem law_multiples {h : ℝ} (hh : 0 ≤ h) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    IdentDistrib (joint D V (d*h + e*h))
      (fun ω : Ω × Ω => join (joint D V (d*h) ω.1, joint D V (e*h) ω.2))
      prob (prob.prod prob) := by
  have hf (k : ℕ) :
      IdentDistrib (approx D V (d*h + e*h) ((d+e)*2^k))
        (fun ω : Ω × Ω => join (approx D V (d*h) (d*2^k) ω.1,
          approx D V (e*h) (e*2^k) ω.2)) prob (prob.prod prob) := by
    have ht (a : ℕ) : ((a*2^k : ℕ) : ℝ) * (h / (2 : ℝ)^k) = a*h := by
      push_cast
      field_simp
    have hl := approx_law D V (show 0 ≤ h / (2 : ℝ)^k by positivity)
      (show 1 ≤ d*2^k by exact Nat.mul_pos hd (by positivity))
      (show 1 ≤ e*2^k by exact Nat.mul_pos he (by positivity))
    rw [← Nat.add_mul, ht, ht, ht, Nat.cast_add, add_mul] at hl
    exact hl
  refine identDistrib_of_ae_limits hf (by fun_prop) (by fun_prop)
    (ae_tendsto_approx D V _ (by omega)) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := prob)).ae
      (ae_tendsto_approx D V (d*h) hd),
    (Measure.quasiMeasurePreserving_snd (μ := prob)).ae
      (ae_tendsto_approx D V (e*h) he)] with ω h₁ h₂
  exact (continuous_join.tendsto _).comp (h₁.prodMk_nhds h₂)

end TimeGrid
end Hubbard.TraceReplica

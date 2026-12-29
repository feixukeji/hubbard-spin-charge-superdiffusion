module

public import Hubbard.TraceTwoMesh
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mean square differences between successive Brownian Euler meshes

Entrywise conjugation is multiplicative, so the conjugated replica keeps
the ordering of the Euler factors. The four terms in the squared norm
of a mesh difference have the same limiting matrix entry.
-/

@[expose] public section
noncomputable section
open MeasureTheory NormedSpace
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

@[fun_prop] theorem measurable_E (N : ℕ) : Measurable (E D V N) := by
  apply measurable_P
  exact Measurable.of_eval_matrix _ fun _ _ => measurable_affine _ _ _ _

private theorem conj_step (N : ℕ) (x : Fin 3 → ℝ) :
    (starRingEnd ℂ).mapMatrix (step D V N x) =
      step (D.map conj) (fun l => (V l).map conj) N x := by
  ext i j
  simp [RingHom.mapMatrix_apply, step, affine, Matrix.one_apply]

theorem E_conj (N : ℕ) (ω : Ω) (i j : ι) :
    E (D.map conj) (fun l => (V l).map conj) N ω i j = conj (E D V N ω i j) := by
  have h := map_list_prod (starRingEnd ℂ).mapMatrix
    (List.ofFn fun t => step D V N (inc N t ω))
  simp only [List.map_ofFn, Function.comp_def, conj_step] at h
  exact congrArg (fun A => A i j) h.symm

private theorem square_bound (X Y : Ω → ℂ) (z : ℂ) {A B C D : ℝ}
    (hxx : Integrable (fun ω => X ω * conj (X ω)) prob ∧
      ‖(∫ ω, X ω * conj (X ω) ∂prob) - z‖ ≤ A)
    (hxy : Integrable (fun ω => X ω * conj (Y ω)) prob ∧
      ‖(∫ ω, X ω * conj (Y ω) ∂prob) - z‖ ≤ B)
    (hyx : Integrable (fun ω => Y ω * conj (X ω)) prob ∧
      ‖(∫ ω, Y ω * conj (X ω) ∂prob) - z‖ ≤ C)
    (hyy : Integrable (fun ω => Y ω * conj (Y ω)) prob ∧
      ‖(∫ ω, Y ω * conj (Y ω) ∂prob) - z‖ ≤ D) :
    (∫ ω, ‖X ω - Y ω‖^2 ∂prob) ≤ (A + B) + (C + D) := by
  have he (x y : ℂ) : ((‖x-y‖^2 : ℝ) : ℂ) =
      (x * conj x - x * conj y) - (y * conj x - y * conj y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, sub_mul, mul_sub, mul_sub]
  have h (a b : ℂ) : ‖a-b‖ ≤ ‖a-z‖ + ‖b-z‖ := by
    simpa only [norm_sub_rev z b] using norm_sub_le_norm_sub_add_norm_sub a z b
  rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),
    ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_sub (hxx.1.sub' hxy.1) (hyx.1.sub' hyy.1),
    integral_sub hxx.1 hxy.1, integral_sub hyx.1 hyy.1]
  exact (norm_sub_le ..).trans (add_le_add ((h _ _).trans (add_le_add hxx.2 hxy.2))
    ((h _ _).trans (add_le_add hyx.2 hyy.2)))

variable [Nonempty ι]

/-- The limiting entry is common to all four choices of the meshes. -/
theorem mixed_E_error (u v : Bool) :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ i j : ι,
      Integrable (fun ω => E D V (if u then 2*N else N) ω i j *
        conj (E D V (if v then 2*N else N) ω i j)) prob ∧
      ‖(∫ ω, E D V (if u then 2*N else N) ω i j *
          conj (E D V (if v then 2*N else N) ω i j) ∂prob) -
        exp (gen ![D, D.map conj] ![V, fun l => (V l).map conj])
          (fun _ => i) (fun _ => j)‖ ≤ C / (N:ℝ) := by
  obtain ⟨C, hC, h⟩ := TraceCouple.twoMesh_error
    ![D, D.map conj] ![V, fun l => (V l).map conj] ![u, v]
  refine ⟨C, hC, fun N hN i j => ?_⟩
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, E_conj] using!
    h N hN (fun _ => i) (fun _ => j)

theorem memLp_E (N : ℕ) (hN : 1 ≤ N) (i j : ι) :
    MemLp (fun ω => E D V N ω i j) 2 prob := by
  obtain ⟨_, _, h⟩ := mixed_E_error D V false false
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_E D V N).eval_matrix.aestronglyMeasurable).mpr
  simpa only [Bool.false_eq_true, ite_false, norm_mul, Complex.norm_conj, sq] using
    (h N hN i j).1.norm

theorem adjacent_E_error :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ i j : ι,
      (∫ ω, ‖E D V N ω i j - E D V (2*N) ω i j‖^2 ∂prob) ≤ C / (N:ℝ) := by
  obtain ⟨A, hA, ha⟩ := mixed_E_error D V false false
  obtain ⟨B, hB, hb⟩ := mixed_E_error D V false true
  obtain ⟨C, hC, hc⟩ := mixed_E_error D V true false
  obtain ⟨D', hD, hd⟩ := mixed_E_error D V true true
  refine ⟨(A+B)+(C+D'), by positivity, fun N hN i j => ?_⟩
  simp only [add_div]
  exact square_bound (fun ω => E D V N ω i j) (fun ω => E D V (2*N) ω i j) _
    (ha N hN i j) (hb N hN i j) (hc N hN i j) (hd N hN i j)

/-- One bound for all dyadic levels and all entries. -/
theorem dyadic_E_error :
    ∃ C > (0:ℝ), ∀ k : ℕ, ∀ i j : ι,
      (∫ ω, ‖E D V (2^k) ω i j - E D V (2^(k+1)) ω i j‖^2 ∂prob) ≤ C / (2:ℝ)^k := by
  obtain ⟨C, hC, h⟩ := adjacent_E_error D V
  refine ⟨C, hC, fun k i j => ?_⟩
  rw [pow_succ']
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h (2^k) (show 0 < (2:ℕ)^k by positivity) i j

end Hubbard.TraceReplica

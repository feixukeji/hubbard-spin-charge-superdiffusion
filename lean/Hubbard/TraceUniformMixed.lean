module

public import Hubbard.TraceUniformMoment

/-!
# Mixed moments of solutions on the same Brownian space

The two coefficient families can vary independently. Entrywise
conjugation preserves the order of the Euler steps, hence the replica
formula applies to a product with the conjugate of the second entry.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NormedSpace Finset
open scoped Matrix.Norms.L2Operator ENNReal ComplexConjugate
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*}

private theorem tendsto_entry {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : Tendsto A atTop (𝓝 B)) (i j : ι) :
    Tendsto (fun n => A n i j) atTop (𝓝 (B i j)) :=
  ((continuous_id.matrix_elem i j).tendsto B).comp h

private theorem tendsto_conj_matrix {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => (A n).map conj) atTop (𝓝 (B.map conj)) :=
  ((continuous_id.matrix_map Complex.continuous_conj).tendsto B).comp h

variable [Fintype ι] [DecidableEq ι]

theorem tendsto_gen {k : ℕ} {Dn : ℕ → Fin k → Matrix ι ι ℂ}
    {Vn : ℕ → Fin k → Fin 3 → Matrix ι ι ℂ}
    {D : Fin k → Matrix ι ι ℂ} {V : Fin k → Fin 3 → Matrix ι ι ℂ}
    (hd : ∀ i, Tendsto (fun n => Dn n i) atTop (𝓝 (D i)))
    (hv : ∀ i l, Tendsto (fun n => Vn n i l) atTop (𝓝 (V i l))) :
    Tendsto (fun n => gen (Dn n) (Vn n)) atTop (𝓝 (gen D V)) := by
  change Tendsto (fun n (a b : Fin k → ι) => gen (Dn n) (Vn n) a b)
    atTop (𝓝 (fun a b => gen D V a b))
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  simp only [gen_apply]
  refine Tendsto.add (tendsto_finsetSum _ fun i _ =>
    (tendsto_entry (hd i) (a i) (b i)).mul_const _) ?_
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_finsetSum _ fun l _ =>
    (tendsto_entry (hv i l) (a i) (b i)).mul (tendsto_entry (hv j l) (a j) (b j))).mul_const _

variable [Nonempty ι]

section Mixed

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)
  (B : Matrix ι ι ℂ) (W : Fin 3 → Matrix ι ι ℂ)

theorem ae_solution_conj :
    ∀ᵐ ω ∂prob, solution (D.map conj) (fun l => (V l).map conj) ω =
      (solution D V ω).map conj := by
  filter_upwards [ae_tendsto_solution (D.map conj) (fun l => (V l).map conj),
    ae_tendsto_solution D V] with ω hc h
  apply Matrix.ext
  intro i j
  have ht := hc i j
  simp_rw [E_conj] at ht
  exact tendsto_nhds_unique ht (h i j).star

def mixedMoment (i j : ι) : ℂ :=
  ∫ ω, solution D V ω i j * conj (solution B W ω i j) ∂prob

theorem mixedMoment_formula (i j : ι) :
    Integrable (fun ω => solution D V ω i j * conj (solution B W ω i j)) prob ∧
    mixedMoment D V B W i j =
      exp (gen ![D, B.map conj] ![V, fun l => (W l).map conj]) (fun _ => i) (fun _ => j) := by
  let D' := ![D, B.map conj]
  let V' := ![V, fun l => (W l).map conj]
  have h : (fun ω => ∏ t, solution (D' t) (V' t) ω i j) =ᵐ[prob]
      (fun ω => solution D V ω i j * conj (solution B W ω i j)) := by
    filter_upwards [ae_solution_conj B W] with ω hω
    rw [Fin.prod_univ_two]
    change solution D V ω i j * solution (B.map conj) (fun l => (W l).map conj) ω i j = _
    rw [hω, Matrix.map_apply]
  exact ⟨(integrable_prod_solution D' V' (fun _ => i) (fun _ => j)).congr h,
    (integral_congr_ae h.symm).trans (integral_prod_solution D' V' (fun _ => i) (fun _ => j))⟩

theorem integral_solution_sub_sq (i j : ι) :
    ((∫ ω, ‖solution D V ω i j - solution B W ω i j‖^2 ∂prob : ℝ) : ℂ) =
      (mixedMoment D V D V i j - mixedMoment D V B W i j) -
      (mixedMoment B W D V i j - mixedMoment B W B W i j) := by
  have he (x y : ℂ) : ((‖x-y‖^2 : ℝ) : ℂ) =
      (x * conj x - x * conj y) - (y * conj x - y * conj y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, sub_mul, mul_sub, mul_sub]
  have h₁ := (mixedMoment_formula D V D V i j).1
  have h₂ := (mixedMoment_formula D V B W i j).1
  have h₃ := (mixedMoment_formula B W D V i j).1
  have h₄ := (mixedMoment_formula B W B W i j).1
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_sub (h₁.sub' h₂) (h₃.sub' h₄), integral_sub h₁ h₂, integral_sub h₃ h₄]
  rfl

end Mixed

variable {Dn Bn : ℕ → Matrix ι ι ℂ} {Vn Wn : ℕ → Fin 3 → Matrix ι ι ℂ}
  {D B : Matrix ι ι ℂ} {V W : Fin 3 → Matrix ι ι ℂ}

theorem tendsto_mixedMoment (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V))
    (hb : Tendsto Bn atTop (𝓝 B)) (hw : Tendsto Wn atTop (𝓝 W)) (i j : ι) :
    Tendsto (fun n => mixedMoment (Dn n) (Vn n) (Bn n) (Wn n) i j)
      atTop (𝓝 (mixedMoment D V B W i j)) := by
  let A := fun n => ![Dn n, (Bn n).map conj]
  let U := fun n => ![Vn n, fun l => (Wn n l).map conj]
  have hg : Tendsto (fun n => gen (A n) (U n)) atTop
      (𝓝 (gen ![D, B.map conj] ![V, fun l => (W l).map conj])) := by
    apply tendsto_gen
    · intro t
      fin_cases t
      · exact hd
      · exact tendsto_conj_matrix hb
    · intro t l
      fin_cases t
      · exact tendsto_pi_nhds.mp hv l
      · exact tendsto_conj_matrix (tendsto_pi_nhds.mp hw l)
  let _ : NormedAlgebra ℚ (Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ) := .restrictScalars ℚ ℂ _
  simp_rw [fun D V B W => (mixedMoment_formula D V B W i j).2]
  exact tendsto_entry hg.exp (fun _ => i) (fun _ => j)

theorem tendsto_integral_solution_sub_sq
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) (i j : ι) :
    Tendsto (fun n => ∫ ω, ‖solution (Dn n) (Vn n) ω i j - solution D V ω i j‖^2 ∂prob)
      atTop (𝓝 0) := by
  have h₁ := tendsto_mixedMoment hd hv hd hv i j
  have h₂ := tendsto_mixedMoment hd hv (tendsto_const_nhds (x := D))
    (tendsto_const_nhds (x := V)) i j
  have h₃ := tendsto_mixedMoment (tendsto_const_nhds (x := D)) (tendsto_const_nhds (x := V))
    hd hv i j
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((h₁.sub h₂).sub (h₃.sub_const (mixedMoment D V D V i j)))
  simpa only [Function.comp_def, ← integral_solution_sub_sq, Complex.ofReal_re, sub_self,
    Complex.zero_re] using h

end Hubbard.TraceReplica

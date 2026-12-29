module

public import Hubbard.TraceSemigroup
public import Hubbard.TraceNodes
public import Mathlib.Data.Matrix.Block

/-!
# Joint semigroup law for a family of spectral scales

All scales are driven by the same increments. Their block diagonal
system is a single matrix flow, so a single application of the joint
semigroup law keeps both the correlations across scales and the common
longitudinal endpoint.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica

def flow (r t : ℝ) :=
  atTime (spectralD (TraceNodes.target r) 0) (spectralV (TraceNodes.target r)) t

theorem flow_eq (r t : ℝ) (ht : 0 ≤ t) :
    flow r t = G (TraceNodes.target (r * Real.sqrt t)) 0 := by
  have hz : TraceNodes.target (r * Real.sqrt t) =
      (Real.sqrt t : ℂ) * TraceNodes.target r := by
    rw [TraceNodes.target, TraceNodes.target, Complex.ofReal_mul]
    ring
  have hs : (Real.sqrt t : ℂ)^2 = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  have hd : t • spectralD (TraceNodes.target r) 0 =
      spectralD (TraceNodes.target (r * Real.sqrt t)) 0 := by
    rw [hz, spectralD, spectralD, mul_pow, hs, ← Complex.coe_smul, smul_smul]
  have hv : (fun a => Real.sqrt t • spectralV (TraceNodes.target r) a) =
      spectralV (TraceNodes.target (r * Real.sqrt t)) := by
    funext a
    rw [hz, spectralV, spectralV, ← Complex.coe_smul, smul_smul]
  funext ω
  rw [flow, atTime, hd, hv, G]

theorem flow_law (r : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => (flow r (s+t) ω, markTime (s+t) ω))
      (fun w : Ω × Ω => (flow r s w.1 * flow r t w.2, markTime s w.1 + markTime t w.2))
      prob (prob.prod prob) :=
  semigroup_law (spectralD (TraceNodes.target r) 0) (spectralV (TraceNodes.target r)) hs ht

section Blocks

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  (A : ι → Matrix κ κ ℂ) (V : ι → Fin 3 → Matrix κ κ ℂ)

private theorem step_blocks (N : ℕ) (u : Fin 3 → ℝ) :
    step (Matrix.blockDiagonal A) (fun a => Matrix.blockDiagonal fun i => V i a) N u =
      Matrix.blockDiagonal (fun i => step (A i) (V i) N u) := by
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j
  · subst j
    simp [step, affine, Matrix.one_apply]
  · simp [step, affine, Matrix.one_apply, Matrix.blockDiagonal_apply', h]

variable [Fintype ι] [Fintype κ]

private theorem prod_blocks {n : ℕ} (F : Fin n → ι → Matrix κ κ ℂ) :
    (List.ofFn fun j => Matrix.blockDiagonal (F j)).prod =
      Matrix.blockDiagonal (fun i => (List.ofFn fun j => F j i).prod) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact Matrix.blockDiagonal_one.symm
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun j => F j.succ)]
    exact (Matrix.blockDiagonal_mul (F 0) (fun i => (List.ofFn fun j : Fin n => F j.succ i).prod)).symm

theorem E_blockDiagonal (N : ℕ) (ω : Ω) :
    E (Matrix.blockDiagonal A) (fun a => Matrix.blockDiagonal fun i => V i a) N ω =
      Matrix.blockDiagonal (fun i => E (A i) (V i) N ω) := by
  simp only [E, P, step_blocks A V]
  exact prod_blocks (fun j i => step (A i) (V i) N (inc N j ω))

/-- The diagonal blocks agree on every path. Off the diagonal the Euler
sequence is identically zero, so its `limUnder` also vanishes. -/
theorem solution_blockDiagonal (ω : Ω) :
    solution (Matrix.blockDiagonal A) (fun a => Matrix.blockDiagonal fun i => V i a) ω =
      Matrix.blockDiagonal (fun i => solution (A i) (V i) ω) := by
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j
  · subst j
    simp only [solution, Matrix.of_apply, E_blockDiagonal A V, Matrix.blockDiagonal_apply_eq]
  · simp only [solution, Matrix.of_apply, E_blockDiagonal A V, Matrix.blockDiagonal_apply_ne _ _ _ h]
    exact tendsto_const_nhds.limUnder_eq

theorem atTime_blockDiagonal (t : ℝ) (ω : Ω) :
    atTime (Matrix.blockDiagonal A) (fun a => Matrix.blockDiagonal fun i => V i a) t ω =
      Matrix.blockDiagonal (fun i => atTime (A i) (V i) t ω) := by
  simp only [atTime, ← Matrix.blockDiagonal_smul]
  exact solution_blockDiagonal (fun i => t • A i) (fun i a => Real.sqrt t • V i a) ω

/-- Simultaneous splitting for arbitrary equally sized matrix systems
driven by the same path, with one shared endpoint. -/
theorem block_law [Nonempty ι] [Nonempty κ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => ((fun i => atTime (A i) (V i) (s+t) ω), markTime (s+t) ω))
      (fun w : Ω × Ω => ((fun i => atTime (A i) (V i) s w.1 * atTime (A i) (V i) t w.2),
        markTime s w.1 + markTime t w.2)) prob (prob.prod prob) := by
  have hm : Measurable (fun p : Matrix (κ × ι) (κ × ι) ℂ × ℝ => (Matrix.blockDiag p.1, p.2)) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) measurable_snd
    exact Measurable.of_eval_matrix _ fun x y =>
      measurable_fst.eval_matrix (i := (x,i)) (j := (y,i))
  have h := (semigroup_law (Matrix.blockDiagonal A)
    (fun a => Matrix.blockDiagonal fun i => V i a) hs ht).comp hm
  simp only [Function.comp_def, atTime_blockDiagonal A V, ← Matrix.blockDiagonal_mul,
    Matrix.blockDiag_blockDiagonal] at h
  exact h

end Blocks

theorem multi_law {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (r : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => ((fun i => flow (r i) (s+t) ω), markTime (s+t) ω))
      (fun w : Ω × Ω => ((fun i => flow (r i) s w.1 * flow (r i) t w.2),
        markTime s w.1 + markTime t w.2)) prob (prob.prod prob) :=
  block_law (fun i => spectralD (TraceNodes.target (r i)) 0)
    (fun i => spectralV (TraceNodes.target (r i))) hs ht

end Hubbard.TraceSystem

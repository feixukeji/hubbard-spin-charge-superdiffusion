module

public import Hubbard.TraceSpectral
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Spectral polynomial of the finite Brownian mesh

In a single Euler step the identity, noise and drift have spectral
degrees zero, one and two. In an ordered product the intermediate
counter level is exactly the summation index in coefficient convolution.
Taking the trace thus gives the finite expansion on every sample path.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open Line RingSeries TraceBrownian TraceReplica Finset
open Polynomial (monomial)

/-- A single Euler step before evaluation of the spectral parameter. -/
def meshStepPoly (N : ℕ) (ξ : ℝ) (u : Fin 3 → ℝ) : AuxSplit.Mat (Polynomial ℂ) :=
  Matrix.of fun i j =>
    monomial 0 ((1 : AuxSplit.Mat ℂ) i j) +
    monomial 2 ((N : ℂ)⁻¹ * driftBlock ξ i j) +
    monomial 1 (∑ a, (u a : ℂ) * Insertion.e (axis a) i j)

private theorem eval_step (N : ℕ) (ξ : ℝ) (u : Fin 3 → ℝ) (z : ℂ) (i j : Fin 2) :
    (meshStepPoly N ξ u i j).eval z = step (spectralD z ξ) (spectralV z) N u i j := by
  simp only [meshStepPoly, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_monomial,
    pow_zero, mul_one, pow_one, step, affine, spectralD, spectralV, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring

private theorem degree_step (N : ℕ) (ξ : ℝ) (u : Fin 3 → ℝ) (i j : Fin 2) :
    (meshStepPoly N ξ u i j).natDegree ≤ 2 := by
  rw [meshStepPoly, Matrix.of_apply]
  refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_add_le ..).trans (max_le
      ((Polynomial.natDegree_monomial_le _).trans (by decide)) (Polynomial.natDegree_monomial_le _))
  · exact (Polynomial.natDegree_monomial_le _).trans (by decide)

private theorem degree_prod (N : ℕ) (ξ : ℝ) {r : ℕ} (u : Fin r → Fin 3 → ℝ) (i j : Fin 2) :
    ((List.ofFn fun t => meshStepPoly N ξ (u t)).prod i j).natDegree ≤ 2*r := by
  induction r generalizing j with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    split <;> simp
  | succ r ih =>
    rw [List.ofFn_succ', List.prod_concat, Matrix.mul_apply, Nat.mul_succ]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    exact Polynomial.natDegree_mul_le.trans (add_le_add (ih (fun t => u t.castSucc) a)
      (degree_step ..))

variable {K : ℕ}

/-- In a step from level `a` to `b` the degree is `b-a`. Decreasing
transitions vanish, including when the constant coefficient is nonzero. -/
private theorem step_level (N : ℕ) (ξ : ℝ) (u : Fin 3 → ℝ) (a b : Fin (K+1)) (i j : Fin 2) :
    step (D K false ξ) (noise K false) N u (a,i) (b,j) =
      if a.val ≤ b.val then (meshStepPoly N ξ u i j).coeff (b.val - a.val) else 0 := by
  by_cases h : a.val ≤ b.val
  · have h₀ : 0 = b.val - a.val ↔ a = b := by omega
    have h₁ : 1 = b.val - a.val ↔ a.val + 1 = b.val := by omega
    have h₂ : 2 = b.val - a.val ↔ a.val + 2 = b.val := by omega
    simp only [ite_eq_left h, step, Matrix.of_apply, affine, D, noise, vectorEntry, diagSlot,
      RingCrossGenerator.c, axis, Bool.false_eq_true, false_and, true_and, ite_false, mul_ite,
      mul_zero, sum_ite_irrel, sum_const_zero, meshStepPoly, Polynomial.coeff_add,
      Polynomial.coeff_monomial_apply, h₀, h₁, h₂, Matrix.one_apply, Prod.mk.injEq, ite_and]
  · have hn : a ≠ b := by omega
    have h₁ : a.val + 1 ≠ b.val := by omega
    have h₂ : a.val + 2 ≠ b.val := by omega
    simp [h, step, affine, D, noise, Matrix.one_apply, hn, h₁, h₂]

/-- Extend the convolution up to the cutoff by giving the levels above
the destination zero weight. -/
private theorem coeff_mul_levels (p r : Polynomial ℂ) (b : Fin (K+1)) :
    (p*r).coeff b.val = ∑ a : Fin (K+1), p.coeff a.val *
      (if a.val ≤ b.val then r.coeff (b.val - a.val) else 0) := by
  let f := fun d : ℕ => p.coeff d * (if d ≤ b.val then r.coeff (b.val - d) else 0)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range f (K+1)).symm
  trans ∑ d ∈ range b.val.succ, f d
  · refine sum_congr rfl fun d hd => ?_
    simp [f, Nat.le_of_lt_succ (mem_range.mp hd)]
  · refine sum_subset (range_mono (by omega)) fun d _ hd => ?_
    simp only [mem_range] at hd
    simp [f, show ¬ d ≤ b.val by omega]

private theorem coeff_prod (N : ℕ) (ξ : ℝ) {r : ℕ} (u : Fin r → Fin 3 → ℝ)
    (i j : Fin 2) (b : Fin (K+1)) :
    ((List.ofFn fun t => meshStepPoly N ξ (u t)).prod i j).coeff b.val =
      (List.ofFn fun t => step (D K false ξ) (noise K false) N (u t)).prod (0,i) (b,j) := by
  induction r generalizing j b with
  | zero =>
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Polynomial.coeff_one, eq_comm]
  | succ r ih =>
    simp only [List.ofFn_succ', List.prod_concat, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [coeff_mul_levels _ _ b]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (fun t => u t.castSucc) v a, step_level]

/-- Trace of the ordered product of polynomial step matrices. -/
def meshPoly (N : ℕ) (ξ : ℝ) (ω : Ω) : Polynomial ℂ :=
  ∑ i : Fin 2, (List.ofFn fun t => meshStepPoly N ξ (inc N t ω)).prod i i

theorem natDegree_meshPoly (N : ℕ) (ξ : ℝ) (ω : Ω) : (meshPoly N ξ ω).natDegree ≤ 2*N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    degree_prod N ξ (fun t => inc N t ω) i i

theorem eval_meshPoly (N : ℕ) (z : ℂ) (ξ : ℝ) (ω : Ω) :
    (meshPoly N ξ ω).eval z = meshTrace N z ξ ω := by
  have hs (u : Fin 3 → ℝ) :
      (Polynomial.evalRingHom z).mapMatrix (meshStepPoly N ξ u) =
        step (spectralD z ξ) (spectralV z) N u :=
    Matrix.ext fun i j => eval_step N ξ u z i j
  have h := map_list_prod (Polynomial.evalRingHom z).mapMatrix
    (List.ofFn fun t => meshStepPoly N ξ (inc N t ω))
  simp only [List.map_ofFn, Function.comp_def, hs] at h
  rw [meshPoly, Polynomial.eval_finsetSum, meshTrace, Matrix.trace]
  exact sum_congr rfl fun i _ => congrArg (fun A => A i i) h

theorem coeff_meshPoly (N q : ℕ) (ξ : ℝ) (ω : Ω) :
    (meshPoly N ξ ω).coeff q = meshCoeff N q ξ ω := by
  rw [meshPoly, Polynomial.finsetSum_coeff, meshCoeff]
  refine sum_congr rfl fun i _ => ?_
  rw [show readLevel q q i = (Fin.last q, i) by simp [readLevel, Fin.ext_iff]]
  exact coeff_prod N ξ (fun t => inc N t ω) i i (Fin.last q)

/-- Exact spectral expansion of the finite Euler trace, path by path. -/
theorem meshTrace_eq_sum (N : ℕ) (z : ℂ) (ξ : ℝ) (ω : Ω) :
    meshTrace N z ξ ω = ∑ q ∈ range (2*N+1), z^q * meshCoeff N q ξ ω := by
  rw [← eval_meshPoly, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_meshPoly N ξ ω))]
  exact sum_congr rfl fun q _ => by rw [coeff_meshPoly, mul_comm]

theorem meshCoeff_eq_zero (N q : ℕ) (ξ : ℝ) (ω : Ω) (hq : 2*N < q) :
    meshCoeff N q ξ ω = 0 := by
  rw [← coeff_meshPoly]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_meshPoly N ξ ω).trans_lt hq)

end Hubbard.TraceSystem

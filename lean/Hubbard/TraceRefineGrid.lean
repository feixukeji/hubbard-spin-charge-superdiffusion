module

public import Hubbard.TraceSolution
public import Hubbard.TraceTwoMeshMean
public import Hubbard.TraceCouple

/-!
# Grouping a Brownian mesh into blocks of arbitrary fixed length

For `d*N` fine steps we use `N` independent arrays of `d` increments.
The coarse increment is their sum on every path. The coarse Euler step
adds their deviations from the identity while the fine step multiplies
the same factors in order.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace Hubbard.TraceReplica.Refine
open TraceBrownian

abbrev Sample := Fin 3 → ℝ
abbrev Block (d : ℕ) := Fin d → Sample
abbrev iid {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) :=
  Measure.pi fun _ : Fin n => μ

variable {d N : ℕ}

def index (ij : Fin N × Fin d) : Fin (d*N) :=
  ⟨d*ij.1.val + ij.2.val, calc
    _ < d * ij.1.val + d := Nat.add_lt_add_left ij.2.isLt _
    _ = d * (ij.1.val + 1) := (Nat.mul_succ ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ ij.1.isLt⟩

theorem index_injective : Function.Injective (index (d := d) (N := N)) := by
  intro x y h
  apply finProdFinEquiv.injective
  apply Fin.ext
  change x.2.val + d*x.1.val = y.2.val + d*y.1.val
  rw [Nat.add_comm, Nat.add_comm y.2.val]
  exact congrArg Fin.val h

def blocks (d N : ℕ) (ω : Ω) (i : Fin N) (j : Fin d) : Sample :=
  inc (d*N) (index (i,j)) ω

theorem blocks_law (d N : ℕ) :
    HasLaw (blocks d N) (iid (iid (noiseLaw (d*N)) d) N) prob := by
  have h : HasLaw (fun ω (ij : Fin N × Fin d) => inc (d*N) (index ij) ω)
      (Measure.pi fun _ : Fin N × Fin d => noiseLaw (d*N)) prob :=
    ((iIndepFun_inc (d*N)).precomp index_injective).hasLaw_pi (fun ij => inc_hasLaw _ (index ij))
  have hc : HasLaw (MeasurableEquiv.curry (Fin N) (Fin d) Sample)
      (iid (iid (noiseLaw (d*N)) d) N)
      (Measure.pi fun _ : Fin N × Fin d => noiseLaw (d*N)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin d) => noiseLaw (d*N))
  exact hc.comp h

private theorem sum_coord (x : Block d) (a : Fin 3) : (∑ j, x j) a = ∑ j, x j a :=
  Finset.sum_apply a univ (fun i (b : Fin 3) => x i b)

theorem sum_block (hd : 1 ≤ d) (i : Fin N) (ω : Ω) :
    ∑ j, blocks d N ω i j = inc N i ω := by
  have hd' : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext a
  rw [sum_coord]
  let f := fun j : ℕ => B a (((d : ℝ≥0)*i.val + j) / (d*N)) ω
  calc
    _ = ∑ j : Fin d, (f (j.val+1) - f j.val) := by
      simp [blocks, index, f, inc, Δ, add_assoc]
    _ = f d - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), sum_range_sub]
    _ = inc N i ω a := by
      simp only [f, Nat.cast_zero, add_zero, inc, Δ, Pi.sub_apply,
        show (d : ℝ≥0)*i.val + d = (d : ℝ≥0)*(i.val+1) by ring, mul_div_mul_left _ _ hd']

variable {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

theorem step_sum (hd : 1 ≤ d) (N : ℕ) (x : Block d) :
    1 + ∑ j, (step D V (d*N) (x j) - 1) = step D V N (∑ j, x j) := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (d : ℂ) * ((d*N : ℕ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [Nat.cast_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hd', mul_one]
  have ha (a b c : ℂ) : a+b+c-a = b+c := by abel
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, step, Matrix.of_apply,
    affine, sum_coord, Complex.ofReal_sum, ha, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, he, sum_comm]
  simp only [Finset.sum_mul, add_assoc]

variable [Fintype ι]

def factor (b : Bool) (m : ℕ) (x : Block d) : Matrix ι ι ℂ :=
  if b then (List.ofFn fun j => step D V m (x j)).prod
  else 1 + ∑ j, (step D V m (x j) - 1)

theorem prod_factor (hd : 1 ≤ d) (N : ℕ) (ω : Ω) (b : Bool) :
    (List.ofFn fun i => factor D V b (d*N) (blocks d N ω i)).prod =
      E D V (if b then d*N else N) ω := by
  cases b
  · simp only [factor, Bool.false_eq_true, ite_false, step_sum D V hd, sum_block hd]
    rfl
  · change _ = (List.ofFn fun j : Fin (d*N) => step D V (d*N) (inc (d*N) j ω)).prod
    rw [List.ofFn_mul' (fun j : Fin (d*N) => step D V (d*N) (inc (d*N) j ω)),
      List.prod_flatten, List.map_ofFn]
    rfl

end Hubbard.TraceReplica.Refine

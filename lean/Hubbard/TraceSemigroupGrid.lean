module

public import Hubbard.TraceSplitLaw
public import Hubbard.TraceRefine

/-!
# Concatenation of Brownian grids of unequal lengths

For a common step duration `h`, the increments on the unit grid with
`N` steps are scaled by `√(N*h)`. Every coordinate then has variance
`h`, independently of `N`. Cutting the time array after any prescribed
number of steps gives independent arrays with this same coordinate law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Hubbard.TraceReplica.TimeGrid
open TraceBrownian
open TraceSystem.Split (Grid)

def drive (h : ℝ) (N : ℕ) (ω : Ω) : Grid N :=
  fun i a => Real.sqrt ((N : ℝ)*h) * inc N i ω a

def law (h : ℝ) := Measure.pi fun _ : Fin 3 => gaussianReal 0 h.toNNReal

instance (h : ℝ) : IsProbabilityMeasure (law h) := by unfold law; infer_instance

@[fun_prop] theorem measurable_drive (h : ℝ) (N : ℕ) : Measurable (drive h N) := by
  unfold drive
  fun_prop

theorem independent_drive (h : ℝ) (N : ℕ) :
    iIndepFun (fun i ω => drive h N ω i) prob :=
  (iIndepFun_inc N).comp (fun _ x a => Real.sqrt ((N : ℝ)*h) * x a) (fun _ => by fun_prop)

variable {h : ℝ}

theorem drive_hasLaw (hh : 0 ≤ h) (N : ℕ) (i : Fin N) :
    HasLaw (fun ω => drive h N ω i) (law h) prob := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have hv : NNReal.mk ((Real.sqrt ((N : ℝ)*h))^2) (sq_nonneg _) * (1 / (N : ℝ≥0)) =
      h.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
      Real.coe_toNNReal _ hh]
    change (Real.sqrt ((N : ℝ)*h))^2 * (1 / (N : ℝ)) = h
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have ha : iIndepFun (fun a => Δ N a i) prob :=
    (iIndepFun_Δ N).precomp (g := fun a => (a,i)) (fun _ _ he => (Prod.mk.inj he).1)
  have hi : iIndepFun (fun a ω => drive h N ω i a) prob :=
    ha.comp (fun _ x => Real.sqrt ((N : ℝ)*h) * x) (fun _ => by fun_prop)
  refine hi.hasLaw_pi fun a => ?_
  have he := gaussianReal_const_mul (Δ_hasLaw N a i) (Real.sqrt ((N : ℝ)*h))
  rw [mul_zero, hv] at he
  exact he

theorem drive_preserving (hh : 0 ≤ h) (N : ℕ) :
    MeasurePreserving (drive h N) prob (Measure.pi fun _ : Fin N => law h) :=
  ((independent_drive h N).hasLaw_pi (drive_hasLaw hh N)).measurePreserving (measurable_drive h N)

def cut (N M : ℕ) (x : Grid (N+M)) : Grid N × Grid M :=
  (fun i => x (Fin.castAdd M i), fun i => x (Fin.natAdd N i))

theorem cut_law (hh : 0 ≤ h) (N M : ℕ) :
    IdentDistrib (fun ω => cut N M (drive h (N+M) ω))
      (fun ω : Ω × Ω => (drive h N ω.1, drive h M ω.2)) prob (prob.prod prob) := by
  have ha : HasLaw (fun ω (j : Fin N ⊕ Fin M) => drive h (N+M) ω (finSumFinEquiv j))
      (Measure.pi fun _ : Fin N ⊕ Fin M => law h) prob :=
    ((independent_drive h (N+M)).precomp finSumFinEquiv.injective).hasLaw_pi
      (fun j => drive_hasLaw hh _ (finSumFinEquiv j))
  have hc := (measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin M => law h)).hasLaw.comp ha
  exact hc.identDistrib ((drive_preserving hh N).prod (drive_preserving hh M)).hasLaw

end Hubbard.TraceReplica.TimeGrid

module

public import Hubbard.CubicLeading
public import Hubbard.CubicInsertionGeometry

/-!
# Branches of a single cubic step

A new derivative has a choice of cross product, derivative location and
cross-product component. An old derivative chooses one of the old spins
and one component. Every summand carries precisely two extra normalized
spins. The sign of the order and the factor one third are real scalars.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

abbrev Branch (m : ℕ) := (Bool × Bool × Bool) ⊕ (Fin m × Bool)

variable {m : ℕ}

def branchCost (p : Model) : ℝ := (2*susceptibility p .spin)⁻¹ * absMass p

theorem branchCost_pos (p : Model) : 0 < branchCost p :=
  mul_pos (inv_pos.mpr (mul_pos (by norm_num) (susceptibility_pos p .spin))) (absMass_pos p)

theorem branchCost_cast (p : Model) :
    (branchCost p : ℂ) = scale p * (absMass p : ℂ) := by
  simp [branchCost,scale]

theorem card_branch (m : ℕ) : Fintype.card (Branch m) = 8+2*m := by
  simp only [Branch,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

def otherAxis : Axis → Axis
  | .x => .y
  | .y => .x
  | .z => .y

def component (neg : Bool) : ℝ := if neg then -1 else 1

def cutoffFactor (lead : Bool) : ℝ := if lead then 1 else 1/3

def orderSign (σ : TripleOrder) : ℝ := if σ.symm 0 < σ.symm 1 then 1 else -1

def orderLast (σ : TripleOrder) : ℝ := if σ.symm 1 < σ.symm 2 then 1 else 0

def orderOld (σ : TripleOrder) : ℝ := if σ.symm 0 < σ.symm 1 then 1 else 0

def newWeight (last : Bool) (σ : TripleOrder) :=
  if last then orderLast σ else orderSign σ

def sourceAt (lead : Bool) (f : Profile m) := if lead then f else partialAt none f

def components (last neg : Bool) (b : Axis) : Fin 3 → Axis :=
  let c := otherAxis b
  if last then (if neg then ![c,c,b] else ![c,b,c])
  else (if neg then ![c,b,c] else ![b,c,c])

namespace Branch

def lead : Branch m → Bool
  | .inl (_,d,_) => d
  | .inr _ => false

def source : Branch m → Profile m → Profile m
  | .inl (_,d,_), f => sourceAt d f
  | .inr (i,_), f => partialAt (some i) f

def current : Branch m → InsertSites m
  | .inl _ => .inl 0
  | .inr (i,_) => .inr i

def axes : Branch m → Axis → (Fin m → Axis) → InsertSites m → Axis
  | .inl (last,_,neg), b, a => Sum.elim (components last neg b) a
  | .inr (_,neg), b, a => Sum.elim (components false neg b) a

def weight : Branch m → Model → TripleOrder → ℝ
  | .inl (last,d,neg), p, σ => branchCost p * newWeight last σ * cutoffFactor d * component neg
  | .inr (_,neg), p, σ => branchCost p * orderOld σ * component neg

theorem weight_le (e : Branch m) (p : Model) (σ : TripleOrder) :
    |e.weight p σ| ≤ branchCost p := by
  have hc (n : Bool) : |component n| = 1 := by cases n <;> simp [component]
  have hd (d : Bool) : |cutoffFactor d| ≤ 1 := by cases d <;> norm_num [cutoffFactor]
  have ho : |orderOld σ| ≤ 1 := by unfold orderOld; split <;> norm_num
  have hn (l : Bool) : |newWeight l σ| ≤ 1 := by
    unfold newWeight orderLast orderSign
    split_ifs <;> norm_num
  have hp := branchCost_pos p
  rcases e with ⟨l,d,n⟩ | ⟨i,n⟩
  · simp only [weight,abs_mul,hc,mul_one,abs_of_pos hp]
    exact (mul_le_of_le_one_right (by positivity) (hd d)).trans
      (mul_le_of_le_one_right hp.le (hn l))
  · simp only [weight,abs_mul,hc,mul_one,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le ho

end Branch
end Hubbard.Line.Cubic

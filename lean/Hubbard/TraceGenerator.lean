module

public import Hubbard.RingGrading
public import Hubbard.RingStatic
public import Hubbard.TraceSystem
public import Hubbard.TraceSolution

/-!
# Evaluation and first drift derivative of the Brownian moment generator

Each entry between the input and output counter indices has a prescribed
degree. Its entire exponential reduces to a single matrix power, even
at nonzero drift. The derivative can then be taken in that finite product.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open Line RingSeries RingEvent TraceReplica Finset

def response (p : Model) := ordinaryEdge p / (2 * susceptibility p .spin)

def drives (K : ℕ) (s : Slots) (ξ : ℝ) (i : Fin s.length) := D K (s.get i).isNone ξ
def fields (K : ℕ) (s : Slots) (i : Fin s.length) := noise K (s.get i).isNone

variable (p : Model)

theorem drive_response (K : ℕ) (z : Bool) (ξ : ℝ) :
    D K z (ξ * response p) = drift K z p false + ξ • drift K z p true := by
  ext x y
  simp only [D,drift,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    RingLocalGenerator.target,Bool.false_eq_true,ite_true,ite_false]
  split
  · simp only [driftBlock,Matrix.add_apply,Matrix.smul_apply,Complex.ofReal_mul,
      response,← Complex.coe_smul,smul_smul]
  · simp

theorem gen_response (K : ℕ) (s : Slots) (ξ : ℝ) :
    gen (drives K s (ξ * response p)) (fields K s) =
      generator p K s false + ξ • generator p K s true := by
  apply Matrix.ext
  intro x y
  simp only [generator,gen_apply,drives,fields,drive_response,Matrix.add_apply,
    Matrix.smul_apply,replicaNoise,Bool.false_eq_true,ite_true,ite_false,Pi.zero_apply,
    Matrix.zero_apply,zero_mul,sum_const_zero,add_zero,add_mul,smul_mul_assoc,sum_add_distrib,
    Finset.smul_sum]
  abel

section Derivative
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]

def insertions (A B : R) (P : ℕ) :=
  orderedCoef true (fun c (_ : Fin P) => if c then B else A)

omit [NormOneClass R] [NormedAlgebra ℝ R] in
theorem insertions_succ (A B : R) (P : ℕ) :
    insertions A B (P+1) = B * A^P + A * insertions A B P := by
  simp only [insertions,orderedCoef,ite_true,Bool.false_eq_true,ite_false]
  rw [Fin.sum_univ_succ]
  simp only [List.ofFn_succ,List.prod_cons,Fin.succ_ne_zero,fun i : Fin P => (Fin.succ_ne_zero i).symm,
    Fin.succ_inj,ite_true,ite_false,List.ofFn_const,List.prod_replicate,Finset.mul_sum]

omit [NormOneClass R] in
theorem powers_deriv (A B : R) (P : ℕ) :
    HasDerivAt (fun t : ℝ => (A + t • B)^P) (insertions A B P) 0 := by
  induction P with
  | zero =>
    simpa [insertions,orderedCoef] using (hasDerivAt_const (0:ℝ) (1:R))
  | succ P ih =>
    have h : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A)
    simp_rw [pow_succ',insertions_succ]
    simpa only [zero_smul,add_zero] using h.fun_mul ih
end Derivative

variable {K : ℕ}

def targetMoment (K : ℕ) (s : Slots) (ξ : ℝ) : ℂ :=
  ∑ x ∈ starts s, NormedSpace.exp (gen (drives K s ξ) (fields K s))
    (initial K (s := s) x) (finalIndex K s x)

theorem gen_raises (K : ℕ) (s : Slots) (ξ : ℝ) :
    Raises 2 (gen (drives K s (ξ * response p)) (fields K s)) := by
  rw [gen_response,← Complex.coe_smul]
  exact (generator_raises p K s false).add ((generator_raises p K s true).smul _)

theorem moment_even (s : List ℕ) (u P : ℕ) (hd : u+s.sum = 2*P)
    (hK : 1 ≤ K) (hs : ∀ k ∈ s, k ≤ K) (ξ : ℝ) :
    targetMoment K (slots s u) (ξ * response p) =
      (∑ x ∈ starts (slots s u),
        ((generator p K (slots s u) false + ξ • generator p K (slots s u) true)^P)
          (initial K (s := slots s u) x) (finalIndex K (slots s u) x)) / (P.factorial:ℂ) := by
  rw [targetMoment,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [(gen_raises p _ _ _).exponential _ _ P,gen_response]
  rw [initial_level,end_level_slots hK _ _ _ hs,zero_add,hd]

theorem moment_odd (s : List ℕ) (u : ℕ) (hd : Odd (u+s.sum))
    (hK : 1 ≤ K) (hs : ∀ k ∈ s, k ≤ K) (ξ : ℝ) :
    targetMoment K (slots s u) (ξ * response p) = 0 := by
  refine sum_eq_zero fun x _ => (gen_raises p _ _ _).exponential_odd _ _ ?_
  intro j
  rw [initial_level,end_level_slots hK _ _ _ hs,zero_add]
  rw [Nat.odd_iff] at hd
  omega

private theorem eval_deriv {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (P : ℕ) (x y : ι) :
    HasDerivAt (fun t : ℝ => ((A + t • B)^P) x y) (insertions A B P x y) 0 := by
  let ev : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun Z => Z x y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) (powers_deriv A B P)

theorem value_and_deriv (s : List ℕ) (u : ℕ) (hd : 0 < u+s.sum) :
    targetMoment (u+s.sum) (slots s u) 0 = limitWord p false s u ∧
    HasDerivAt (fun t : ℝ => targetMoment (u+s.sum) (slots s u) (t * response p))
      (limitWord p true s u) 0 := by
  have hs (k) (hk : k ∈ s) : k ≤ u+s.sum :=
    (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (Nat.le_add_left ..)
  by_cases he : Even (u+s.sum)
  · have he' : u+s.sum = 2*((u+s.sum)/2) := by rw [Nat.even_iff] at he; omega
    have h := moment_even p s u _ he' hd hs
    constructor
    · simpa only [zero_mul,zero_smul,add_zero,limitWord,ite_eq_left he,readPower,
        orderedCoef,Bool.false_eq_true,ite_false,List.ofFn_const,List.prod_replicate] using h 0
    · simp_rw [h]
      rw [limitWord,ite_eq_left he,readPower]
      apply HasDerivAt.div_const
      refine HasDerivAt.fun_sum fun x _ => ?_
      exact eval_deriv _ _ _ _ _
  · have h := moment_odd p s u (Nat.not_even_iff_odd.mp he) hd hs
    constructor
    · rw [limitWord,ite_eq_right he]
      simpa only [zero_mul] using h 0
    simp_rw [h]
    rw [limitWord,ite_eq_right he]
    exact hasDerivAt_const _ _

end Hubbard.TraceSystem

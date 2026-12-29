module

public import Hubbard.RingExpandTrace
public import Hubbard.RingExpansionBound
public import Hubbard.RingScalar
public import Hubbard.RingGaussianMoment

/-! # Ordered trace monomials multiplied by the total longitudinal spin -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingMarked Gaussian RingTest Fock Finset

variable (p : Model) {n : ℕ} [NeZero n]

def traceCoeff (p : Model) (n : ℕ) [NeZero n] (k : ℕ) : Chain.Space (2*n) :=
  scale n k • ringTrace annihilator p.U k

def spinCoeff (n : ℕ) : Chain.Space (2*n) := scale n 1 • totalSpin (2*n)

def rawProduct (p : Model) (n : ℕ) [NeZero n] (s : List ℕ) : Chain.Space (2*n) :=
  (s.map (traceCoeff p n)).prod

def rawTest (p : Model) (n : ℕ) [NeZero n] (s : List ℕ) : Chain.Space (2*n) :=
  spinCoeff n * rawProduct p n s

theorem trace_expansion (hh : p.h = 0) (hn : 6 ≤ n) {k : ℕ} (hk : 0 < k) :
    Expansion p (bound p) false k (200^k) (fun _ : Unit => traceCoeff p n k) := by
  have h := head_expansion p hh hn false hk
  rw [head_false _ _ (car_chain _) (by omega) hk] at h
  exact h

theorem diff_expansion (hh : p.h = 0) (hu : p.U ≠ 0) (hn : 6 ≤ n) {k : ℕ} (hk : 0 < k) :
    Expansion p (bound p) true k (200^k) (fun _ : Unit => derivative p (traceCoeff p n k)) := by
  refine (head_expansion p hh hn true hk).congr fun _ => ?_
  change _ = AuxEnds.deriv (ringH p (2*n)) (scale n k • ringTrace annihilator p.U k)
  rw [map_smul,ringH,hh,ring_derivative _ _ (car_chain _) (by omega),
    head_true _ _ (car_chain _) hu (by omega)]

omit [NeZero n] in
theorem diff_spin (n : ℕ) : derivative p (spinCoeff n) = 0 := by
  change AuxEnds.deriv (ringH p (2*n)) (scale n 1 • totalSpin (2*n)) = _
  rw [map_smul]
  exact (congrArg (scale n 1 • ·)
    ((car_chain (2*n)).total_conservation .spin (Chain.ringBonds (2*n)) p.U p.μ p.h)).trans
    (smul_zero _)

theorem product_expansion (hh : p.h = 0) (hu : p.U ≠ 0) (hn : 6 ≤ n)
    (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) :
    Expansion p (bound p) false s.sum (200^s.sum) (fun _ : Unit => rawProduct p n s) ∧
    Expansion p (bound p) true s.sum (s.length * 200^s.sum) (fun _ : Unit =>
      derivative p (rawProduct p n s)) := by
  induction s with
  | nil =>
    simp only [List.sum_nil,List.length_nil,pow_zero,Nat.cast_zero,rawProduct,
      List.map_nil,List.prod_nil,derivative,mul_one,one_mul,sub_self,smul_zero]
    exact ⟨Expansion.one,Expansion.zero⟩
  | cons k s ih =>
    obtain ⟨hk,hs⟩ := List.forall_mem_cons.mp hs
    obtain ⟨ha,hb⟩ := ih hs
    have hx := trace_expansion p hh hn hk
    have hy := diff_expansion p hh hu hn hk
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,pow_add]
    refine ⟨hx.mul ha,?_⟩
    have he := (hy.mul ha).add (hx.mul hb)
    rw [show (200:ℝ)^k * 200^s.sum + 200^k * (s.length * 200^s.sum) =
        ((s.length:ℝ)+1) * (200^k * 200^s.sum) by ring] at he
    refine he.congr fun _ => ?_
    rw [show rawProduct p n (k::s) = traceCoeff p n k * rawProduct p n s from rfl,
      derivative_product]

theorem rawTest_expansion (hh : p.h = 0) (hu : p.U ≠ 0) (hn : 6 ≤ n)
    (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) :
    Expansion p (bound p) true (1+s.sum) (s.length * 200^s.sum) (fun _ : Unit =>
      derivative p (rawTest p n s)) := by
  have he := (spin_expansion p (n := n) hh).mul (product_expansion p hh hu hn s hs).2
  rw [one_mul] at he
  refine he.congr fun _ => ?_
  rw [rawTest,derivative_product,diff_spin,zero_mul,zero_add]
  rfl

def χfactor (p : Model) := (Real.sqrt (susceptibility p .spin) : ℂ)⁻¹

theorem scale_split (n k : ℕ) :
    (Real.sqrt (susceptibility p .spin * (2*n:ℕ)) : ℂ)⁻¹ ^ k =
      χfactor p ^ k * scale n k := by
  rw [Real.sqrt_mul (susceptibility_pos p .spin).le,Complex.ofReal_mul,
    mul_inv, mul_pow, χfactor,scale,Complex.ofReal_inv]

theorem spin_split (n : ℕ) : normalizedSpin p (2*n) = χfactor p • spinCoeff n := by
  have h := scale_split p n 1
  rw [pow_one,pow_one] at h
  rw [normalizedSpin,h,mul_smul]
  rfl

theorem product_split (s : List ℕ) :
    (s.map (fun k => X p (2*n) k)).prod = χfactor p ^ s.sum • rawProduct p n s := by
  induction s with
  | nil => simp [rawProduct]
  | cons k s ih =>
    rw [List.map_cons,List.prod_cons,ih,List.sum_cons,pow_add,
      show rawProduct p n (k::s) = traceCoeff p n k * rawProduct p n s from rfl,
      X,scale_split,traceCoeff,mul_smul,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem spin_comm (k : ℕ) : Commute (normalizedSpin p (2*n)) (X p (2*n) k) := by
  rw [normalizedSpin,X]
  apply Commute.smul_left
  apply Commute.smul_right
  have h := M_comm_ringTrace (car_chain (2*n)) p.U k 2
  rw [AuxPhysical.M,Finset.sum_apply] at h
  exact h

theorem product_comm (s : List ℕ) :
    Commute (normalizedSpin p (2*n)) (s.map (fun k => X p (2*n) k)).prod := by
  induction s with
  | nil => simp
  | cons k s ih => exact (spin_comm p k).mul_right ih

theorem spin_self (L : ℕ) : star (normalizedSpin p L) = normalizedSpin p L := by
  simp only [normalizedSpin,totalSpin,star_smul,star_sum,spinZ,num,hop,star_sub,star_mul,star_star]
  simp

end Hubbard.RingSeries

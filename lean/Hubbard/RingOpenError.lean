module

public import Hubbard.RingOpenProduct
public import Hubbard.RingCutExpansion

/-! # Replacing all circular ordering constraints by linear ones -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked Fock Finset

variable (p : Model) {n : ℕ} [NeZero n]

theorem trace_difference (k : ℕ) (a : Fin (2*n)) :
    traceCoeff p n k - intervalTrace p a k = ringShift a (cutError p n k) := by
  rw [cutError,map_sub,shift_traceCoeff,← shift_intervalTrace]
  simp only [intervalTrace,tiled,read_zero_eq,openCoeff]

def summedDifference (p : Model) (n : ℕ) [NeZero n] (s : List ℕ) :=
  ∑ a : Fin (2*n), (rawProduct p n s - intervalProduct p a s)

theorem difference_step (k : ℕ) (s : List ℕ) :
    summedDifference p n (k::s) =
      traceCoeff p n k * summedDifference p n s +
        ∑ a : Fin (2*n), ringShift a (cutError p n k) * intervalProduct p a s := by
  rw [summedDifference,summedDifference,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← trace_difference,sub_mul,mul_sub,sub_add_sub_cancel]
  rfl

theorem difference_expansion (hh : p.h = 0) (hn : 6 ≤ n) (s : List ℕ)
    (hs : ∀ k ∈ s, 0 < k) :
    Expansion p (bound p) false s.sum (32 * (2^s.length * 200^s.sum))
      (fun _ : Unit => summedDifference p n s) := by
  induction s with
  | nil =>
    simp only [summedDifference,rawProduct,intervalProduct,List.map_nil,List.prod_nil,sub_self,
      sum_const_zero]
    exact Expansion.zero.mono le_rfl (by positivity)
  | cons k s ih =>
    obtain ⟨hk,hq⟩ := List.forall_mem_cons.mp hs
    have hy := (trace_expansion p hh hn hk).mul (ih hq)
    have hz := close_crossing p hh hn
      (intervalProduct_expansion p hh hn s (ι := Unit × Fin (2*n)) Prod.snd) k
    rw [List.sum_cons,List.length_cons]
    refine ((hy.add hz).mono le_rfl ?_).congr fun b => ?_
    · rw [pow_succ,pow_add]
      exact le_of_eq (by ring)
    · rw [difference_step]
      simp only [shift_cutError p hn]

theorem shift_rawProduct (s : List ℕ) (a : Fin (2*n)) :
    ringShift a (rawProduct p n s) = rawProduct p n s := by
  simp only [rawProduct,map_list_prod,List.map_map,Function.comp_def,shift_traceCoeff]

theorem observe_difference (u : ℕ) (b : Bool) (s : List ℕ) :
    observe p b (spinCoeff n ^ u * summedDifference p n s) =
      ((2*n:ℕ):ℂ) * (observe p b (spinCoeff n ^ u * rawProduct p n s) -
        observe p b (spinCoeff n ^ u * intervalProduct p 0 s)) := by
  have h (a : Fin (2*n)) :
      observe p b (spinCoeff n ^ u * (rawProduct p n s - intervalProduct p a s)) =
        observe p b (spinCoeff n ^ u * rawProduct p n s) -
          observe p b (spinCoeff n ^ u * intervalProduct p 0 s) := by
    rw [← observe_shift p b a (spinCoeff n ^ u * intervalProduct p 0 s),map_mul,map_pow,
      shift_spinCoeff,shift_intervalProduct]
    simp only [observe,ringExpect,Thermal.gibbs,mul_sub,Matrix.trace_sub,sub_div]
  rw [summedDifference,mul_sum,observe_sum]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The bound is the same with and without the total current. The
translation average is taken over the entire product, so all open
factors retain one common cut. -/
theorem open_error (hh : p.h = 0) (hn : 6 ≤ n) (u : ℕ) (b : Bool) (s : List ℕ)
    (hs : ∀ k ∈ s, 0 < k) :
    ‖observe p b (spinCoeff n ^ u * rawProduct p n s) -
      observe p b (spinCoeff n ^ u * intervalProduct p 0 s)‖ ≤
      32 * (2^s.length * 200^s.sum) * obsCost p (bound p) (u+s.sum) / ((2*n:ℕ):ℝ) := by
  have he := (spinCoeff_pow p (n := n) hh u).mul (difference_expansion p hh hn s hs)
  have h := he.observe_le b (by omega) (two_le_bound p) ()
  rw [observe_difference,norm_mul,Complex.norm_natCast,one_mul] at h
  exact (le_div_iff₀ (by positivity : 0 < ((2*n:ℕ):ℝ))).mpr ((mul_comm ..).le.trans h)

end Hubbard.RingSeries

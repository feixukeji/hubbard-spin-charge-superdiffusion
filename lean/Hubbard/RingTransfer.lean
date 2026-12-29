module

public import Hubbard.RingFrame

/-!
# The normalized ring block sum as a matrix power

The two transfer matrices correspond to the unmarked and current-marked
choices at one ordered time. The current-marked moment sums over the
possible times of that single mark.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingEvent Finset

variable (p : Model) (n : ℕ) [NeZero n] {P K : ℕ}

section Steps
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Program ι)

def onePath (p : Model) (n : ℕ) [NeZero n] (tag : Fin P → Bool) (h : History P) :=
  ∏ t, localStep p n (tag t) (h t)

theorem transfer_steps (x y : ι) (tag : Fin P → Bool) :
    ((runs M x y P).map (onePath p n tag)).sum =
      (List.ofFn (fun t => transfer M p n (tag t))).prod x y := by
  induction P generalizing x with
  | zero =>
    rw [runs,List.ofFn_zero,List.prod_nil,Matrix.one_apply]
    by_cases h : x = y <;> simp [h,onePath]
  | succ P ih =>
    rw [runs,total_each,List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [Multiset.map_bind,Multiset.sum_bind,← ih u (fun i => tag i.succ)]
    change _ = ((M x u).map (localStep p n (tag 0))).sum * _
    rw [← Multiset.sum_map_mul_right]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun s _ => ?_
    rw [Multiset.map_map,← Multiset.sum_map_mul_left]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun h _ => ?_
    simp only [onePath,Function.comp_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem transfer_history (x y : ι) (b : Bool) (P : ℕ) :
    ((runs M x y P).map (historyValue (localStep p n) b)).sum =
      orderedCoef b (fun c (_ : Fin P) => transfer M p n c) x y := by
  cases b
  · exact transfer_steps p n M x y (fun _ : Fin P => false)
  have he (h : History P) : historyValue (localStep p n) true h =
      ∑ i : Fin P, onePath p n (fun j => if j = i then true else false) h := by
    rw [historyValue,coef,ite_eq_left rfl]
    refine sum_congr rfl fun i _ => ?_
    rw [onePath,← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1])
  have hsum (S : Multiset (History P)) :
      (S.map (historyValue (localStep p n) true)).sum =
      ∑ i : Fin P, (S.map (onePath p n (fun j => if j = i then true else false))).sum := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons h S ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,he h,ih,sum_add_distrib]
  rw [hsum,orderedCoef,ite_eq_left rfl,Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [transfer_steps]
  have hp (j : Fin P) : transfer M p n (if j = i then true else false) =
      if j = i then transfer M p n true else transfer M p n false := by split <;> rfl
  simp_rw [hp]

end Steps

theorem history_normalize (b : Bool) (h : History P) :
    historyValue (localStep p n) b h =
      χfactor p ^ (2*P) * historyValue (blockEntry p n) b h := by
  have hχ : χfactor p ^ 2 = (susceptibility p .spin : ℂ)⁻¹ := by
    rw [χfactor,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (susceptibility_pos p _).le]
  rw [historyValue_eq,historyValue_eq,mul_sum,pow_mul,hχ]
  refine sum_congr rfl fun a _ => ?_
  simp only [localStep,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

def readPower {K : ℕ} (s : Slots) (P : ℕ) (b : Bool)
    (F : Bool → Matrix (Fin s.length → Level K) (Fin s.length → Level K) ℂ) : ℂ :=
  (∑ x ∈ starts s, orderedCoef b (fun c (_ : Fin P) => F c)
    (initial K (s := s) x) (finalIndex K s x)) / (P.factorial:ℂ)

/-- Exact removal of the physical susceptibility normalization and of
all static position variables in the projected leading term. -/
theorem projected_power (hK : 1 ≤ K) (s : List ℕ) (u : ℕ) (b : Bool)
    (hs : ∀ k ∈ s, k ≤ K) (hP : u+s.sum = 2*P) :
    projected p n b s u =
      readPower (K := K) (slots s u) P b (transfer (together (programs K (slots s u))) p n) := by
  rw [projected,blockValue_history p n s u P hP,byTime_shapes,← frame_eq hK P s u hs,
    hP,← mul_div_assoc,readPower]
  congr 1
  have he : χfactor p ^ (2*P) *
      (((frame K P (slots s u)).map (historyValue (blockEntry p n) b)).sum) =
      ((frame K P (slots s u)).map (historyValue (localStep p n) b)).sum := by
    rw [← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun h _ => (history_normalize p n b h).symm)
  rw [he,frame,total_each]
  exact sum_congr rfl fun _ _ => transfer_history .. 

end Hubbard.RingSeries

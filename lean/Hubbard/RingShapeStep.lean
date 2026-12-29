module

public import Hubbard.RingShape

/-! # Recursive evaluation of the ordered position sum -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked RingPlace Fock Finset
variable {n : ℕ} [NeZero n]

def Allowed (l : ℕ → ℕ) (s : Shape) (f : Fin s.length → Fin (2*n)) : Prop :=
  (∀ i, l (rows s i) ≤ (f i).val) ∧ Fits (rows s) (widths s) f

def next (l : ℕ → ℕ) (v : Piece) (x : ℕ) :=
  Function.update l v.row (x+v.width)

omit [NeZero n] in
theorem allowed_cons (l : ℕ → ℕ) (v : Piece) (s : Shape)
    (x : Fin (2*n)) (f : Fin s.length → Fin (2*n)) :
    Allowed l (v::s) (Fin.cons x f) ↔
      (l v.row ≤ x.val ∧ x.val + v.width ≤ 2*n) ∧ Allowed (next l v x.val) s f := by
  have hrows (i : Fin s.length) : rows (v::s) i.succ = rows s i := rfl
  have hwidth (i : Fin s.length) : widths (v::s) i.succ = widths s i := rfl
  have hx : rows (v::s) 0 = v.row := rfl
  have hw : widths (v::s) 0 = v.width := rfl
  let g : Fin (s.length+1) → Fin (2*n) := Fin.cons x f
  have hg (i : Fin s.length) : g i.succ = f i := Fin.cons_succ ..
  have h₀ : g 0 = x := Fin.cons_zero ..
  change Allowed l (v::s) g ↔ _
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨h₁ 0,h₂ 0⟩,?_,?_,?_⟩
    · intro i
      by_cases h : rows s i = v.row
      · have he := h₃ 0 i.succ (Fin.succ_pos _) h.symm
        rw [h₀,hg,hw] at he
        simpa only [next,h,Function.update_self] using he
      · have he := h₁ i.succ
        rwa [next,Function.update_of_ne h,← hrows,← hg]
    · intro i
      rw [← hg,← hwidth]
      exact h₂ _
    · intro i j hij hr
      rw [← hg,← hg j,← hwidth]
      exact h₃ _ _ (Fin.succ_lt_succ_iff.mpr hij) hr
  · rintro ⟨⟨ha,hb⟩,h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i =>
        rw [hg,hrows]
        have h := h₁ i
        by_cases he : rows s i = v.row
        · rw [next,he,Function.update_self] at h
          rw [he]; omega
        · rwa [next,Function.update_of_ne he] at h
    · intro i
      cases i using Fin.cases with
      | zero => exact hb
      | succ i => rw [hg,hwidth]; exact h₂ _
    · intro i j hij hr
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        rw [hg j]
        cases i using Fin.cases with
        | zero =>
          rw [h₀,hw]
          have h := h₁ j
          rw [hx,hrows] at hr
          rwa [next,← hr,Function.update_self] at h
        | succ i =>
          rw [hg,hwidth]
          exact h₃ i j (Fin.succ_lt_succ_iff.mp hij) hr

variable (p : Model)

open Classical in
def sumFrom (p : Model) (n : ℕ) [NeZero n] (l : ℕ → ℕ) (s : Shape) : Chain.Space (2*n) :=
  scale n (size s) • ∑ f : Fin s.length → Fin (2*n),
    if Allowed l s f then word (entries p n s) f else 0

theorem sumShape_eq (s : Shape) : sumShape p n s = sumFrom p n 0 s := by
  classical
  simp only [sumShape,rowWord,size_eq,weighted,sumFrom,mask,Allowed,Pi.zero_apply,Nat.zero_le,
    implies_true,true_and,ite_smul,one_smul,zero_smul]

theorem sumFrom_nil (l : ℕ → ℕ) : sumFrom p n l [] = 1 := by
  simp [sumFrom,size,word,Allowed,Fits,scale]

theorem sumFrom_cons (l : ℕ → ℕ) (v : Piece) (s : Shape) :
    sumFrom p n l (v::s) =
      scale n v.deg • ∑ x : Fin (2*n),
        if l v.row ≤ x.val ∧ x.val+v.width ≤ 2*n then
          ringShift x (v.value p n) * sumFrom p n (next l v x.val) s else 0 := by
  classical
  have hw (x : Fin (2*n)) (f : Fin s.length → Fin (2*n)) :
      word (entries p n (v::s)) (Fin.cons x f) =
        ringShift x (v.value p n) * word (entries p n s) f := by
    unfold word
    erw [List.ofFn_succ]
    simp only [List.prod_cons,Fin.cons_zero,Fin.cons_succ]
    rfl
  have he := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s.length+1) => Fin (2*n)))
    (fun f => if Allowed l (v::s) f then word (entries p n (v::s)) f else 0)
  rw [Fintype.sum_prod_type] at he
  refine Eq.trans (congrArg (scale n (size (v::s)) • ·) he.symm) ?_
  rw [show size (v::s) = v.deg + size s from rfl,scale_add,mul_smul,
    Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply,allowed_cons,hw]
  by_cases h : l v.row ≤ x.val ∧ x.val+v.width ≤ 2*n
  · simp only [h,true_and,ite_true,sumFrom,mul_smul_comm,mul_sum,mul_ite,mul_zero]
  · simp [h]

theorem sumFrom_congr {l m : ℕ → ℕ} {s : Shape} (he : ∀ v ∈ s, l v.row = m v.row) :
    sumFrom p n l s = sumFrom p n m s := by
  classical
  have hr (i) : l (rows s i) = m (rows s i) := he _ (List.get_mem s i)
  have h (f : Fin s.length → Fin (2*n)) : Allowed l s f ↔ Allowed m s f := by
    simp only [Allowed,hr]
  simp only [sumFrom,h]

theorem sumFrom_append (l : ℕ → ℕ) (s t : Shape)
    (hd : ∀ v ∈ s, ∀ u ∈ t, v.row ≠ u.row) :
    sumFrom p n l (s++t) = sumFrom p n l s * sumFrom p n l t := by
  induction s generalizing l with
  | nil => simp [sumFrom_nil]
  | cons v s ih =>
    rw [List.cons_append,sumFrom_cons,sumFrom_cons p l v s,smul_mul_assoc,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split
    · have he : sumFrom p n (next l v x.val) t = sumFrom p n l t :=
        sumFrom_congr p fun u hu => Function.update_of_ne
          (Ne.symm (hd v (List.mem_cons_self ..) u hu)) _ _
      rw [ih _ (fun w hw => hd w (List.mem_cons_of_mem _ hw)),he,mul_assoc]
    · rw [zero_mul]

theorem sumShape_append (s t : Shape) (hd : ∀ v ∈ s, ∀ u ∈ t, v.row ≠ u.row) :
    sumShape p n (s++t) = sumShape p n s * sumShape p n t := by
  simp only [sumShape_eq,sumFrom_append p _ s t hd]

end Hubbard.RingSeries

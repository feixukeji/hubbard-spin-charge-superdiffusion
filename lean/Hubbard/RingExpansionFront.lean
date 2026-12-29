module

public import Hubbard.RingExpansion

/-! # The first positive-degree letter of an ordered word -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingMarked
open Finset

variable {n : ℕ} [NeZero n] {p : Model} {B c : ℝ} {ι : Type}
  {m t : Bool} {d e : ℕ}

theorem scale_add (n d e : ℕ) : scale n (d+e) = scale n d * scale n e :=
  pow_add _ _ _

theorem Expansion.constant (w : ι → ℂ) (hw : ∀ b, ‖w b‖ ≤ 1) :
    Expansion (n := n) p B false 0 1 (fun b => w b • (1 : Chain.Space (2*n))) := by
  have h := Expansion.atom (n := n) (p := p) (B := B) (d := 0) (m := false)
    (k := 0) Fin.elim0 Fin.elim0 Fin.elim0 (fun b _ => w b)
    (fun i => i.elim0) (by simp) (by simp) (fun b _ => hw b)
  simpa [scale,weighted,word] using h

theorem Expansion.one :
    Expansion (n := n) (ι := ι) p B false 0 1 (fun _ => 1) := by
  simpa using (Expansion.constant (n := n) (p := p) (B := B) (fun _ : ι => 1)
    (by simp))

theorem Expansion.sum {α : Type} (s : Finset α)
    (F : α → ι → Chain.Space (2*n))
    (h : ∀ a ∈ s, Expansion p B m d c (F a)) :
    Expansion p B m d (s.card*c) (fun b => ∑ a ∈ s, F a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Expansion.zero (ι := ι) (n := n) (p := p) (B := B) (m := m) (d := d))
  | insert a s ha ih =>
    simp only [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * c) c,sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Expansion.congr {F G : ι → Chain.Space (2*n)}
    (h : Expansion p B m d c F) (hg : ∀ b, F b = G b) : Expansion p B m d c G :=
  funext hg ▸ h

private theorem first_word {k : ℕ} (A : Chain.Space (2*n)) (V : Fin k → Chain.Space (2*n))
    (u : (Fin (k+1) → Fin (2*n)) → ℂ) (x : Fin (2*n)) :
    weighted (Fin.cons A V) u =
      ∑ y : Fin (2*n), ringShift (y+x) A *
        weighted V (fun f => u (Fin.cons (y+x) f)) := by
  unfold weighted
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin (2*n))),
    Fintype.sum_prod_type,← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Fin.consEquiv_apply,word,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,
    mul_smul_comm]
  rfl

/-- The relative starting site `y` runs over the entire ring. For each
prefix the translation `y ↦ y + x b` permutes that ring. In particular,
discarding positions in a gap can be done by setting `w` to zero. -/
theorem Expansion.front {F : ι × Fin (2*n) → Chain.Space (2*n)}
    (h : Expansion p B m d c F) {A : Chain.Space (2*n)} (ha : Letter p B t e A)
    (x : ι → Fin (2*n)) (w : ι → Fin (2*n) → ℂ) (hw : ∀ b y, ‖w b y‖ ≤ 1) :
    Expansion p B (t || m) (e+d) c (fun b =>
      scale n e • ∑ y, w b y • (ringShift (y+x b) A * F (b,y))) := by
  induction h with
  | zero =>
    simp only [mul_zero,smul_zero,sum_const_zero]
    exact Expansion.zero
  | add _ _ ih ig =>
    simp only [mul_add,smul_add,sum_add_distrib]
    exact ih.add ig
  | mono _ hd hc ih => exact ih.mono (Nat.add_le_add_left hd _) hc
  | @atom d k V q tags u hv hd hm hu =>
    let a : Fin (k+1) → Chain.Space (2*n) := Fin.cons A V
    let z : Fin (k+1) → ℕ := Fin.cons e q
    let s : Fin (k+1) → Bool := Fin.cons t tags
    let W := fun (b : ι) (f : Fin (k+1) → Fin (2*n)) =>
      let y := f 0 - x b
      w b y * u (b,y) (fun i => f i.succ)
    have h₁ (i) : Letter p B (s i) (z i) (a i) := by
      cases i using Fin.cases with
      | zero => simpa [s,z,a] using ha
      | succ i => simpa [s,z,a] using hv i
    have h₂ : ∑ i, z i = e + ∑ i, q i := by simp [z,Fin.sum_univ_succ]
    have h₃ (ht : (t || m) = true) : ∃ i, s i = true := by
      rcases Bool.or_eq_true_iff.mp ht with ht|ht
      · exact ⟨0,by simp [s,ht]⟩
      obtain ⟨i,hi⟩ := hm ht
      exact ⟨i.succ,by simp [s,hi]⟩
    have h₄ (b f) : ‖W b f‖ ≤ 1 := by
      dsimp only [W]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ _)).trans (hu _ _)
    refine (Expansion.atom a z s W h₁ (h₂.le.trans (Nat.add_le_add_left hd e)) h₃ h₄).congr ?_
    intro b
    rw [h₂,scale_add,mul_smul]
    unfold a
    rw [first_word A V (W b) (x b),Finset.smul_sum]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have hh : weighted V (fun f => W b (Fin.cons (y+x b) f)) = w b y • weighted V (u (b,y)) := by
      simp only [W,Fin.cons_zero,add_sub_cancel_right,Fin.cons_succ,weighted,Finset.smul_sum,mul_smul]
    rw [hh,mul_smul_comm,mul_smul_comm,smul_comm]

end Hubbard.Line.RingMarked

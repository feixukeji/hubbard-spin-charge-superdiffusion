module

public import Hubbard.RingProgram

/-!
# Layering time histories of simultaneous programs

Splitting a joint intermediate state into its two components separates
the choices of the two programs. At each time their shapes are appended
in slot order. All choices are enumerated as multisets, retaining the
multiplicity of each resulting history.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset

private theorem each_equiv_prod {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (F : γ → Multiset δ) :
    each univ F = each univ fun a => each univ fun b => F (e (a,b)) := by
  unfold each
  rw [← Multiset.map_univ_val_equiv e, Multiset.bind_map]
  change ((univ : Finset α).val.bind fun a => (univ : Finset β).val.map (Prod.mk a)).bind
    (fun p => F (e p)) = _
  simp only [Multiset.bind_assoc, Multiset.bind_map]

private theorem pile_each {α β : Type} {P : ℕ} (s : Finset α) (t : Finset β)
    (X : α → Multiset (History P)) (Y : β → Multiset (History P)) :
    pile (each s X) (each t Y) = each s fun a => each t fun b => pile (X a) (Y b) := by
  simp only [pile, each, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  exact Multiset.bind_bind ..

/-- Prepending the first time commutes with stacking two histories. -/
private theorem pile_first {P : ℕ} (S T : Multiset Shape) (X Y : Multiset (History P)) :
    ((joinShapes S T).bind fun w => (pile X Y).map (Fin.cons w)) =
      pile (S.bind fun s => X.map (Fin.cons s)) (T.bind fun t => Y.map (Fin.cons t)) := by
  simp only [joinShapes, pile, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun s _ => ?_
  rw [Multiset.bind_bind T X]
  refine Multiset.bind_congr fun x _ => Multiset.bind_congr fun t _ =>
    Multiset.map_congr rfl fun y _ => ?_
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- A program whose transitions concatenate those of two independent
programs enumerates precisely the piles of their runs. -/
theorem runs_pair {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Program α) (B : Program β) (M : Program γ) (e : α × β ≃ γ)
    (h : ∀ a b c d, M (e (a,b)) (e (c,d)) = joinShapes (A a c) (B b d))
    (x y : α) (u v : β) (P : ℕ) :
    runs M (e (x,u)) (e (y,v)) P = pile (runs A x y P) (runs B u v P) := by
  induction P generalizing x u with
  | zero =>
    simp only [runs, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hx : x = y <;> by_cases hu : u = v <;> simp [hx, hu, pile]
  | succ P ih =>
    simp only [runs]
    rw [each_equiv_prod e, pile_each]
    unfold each
    refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ => ?_
    rw [h, ih]
    exact pile_first ..

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem runs_no_slots (M : Fin 0 → Program ι) (x y : Fin 0 → ι) (P : ℕ) :
    runs (together M) x y P = {fun _ => []} := by
  induction P generalizing x with
  | zero => simp [runs, Subsingleton.elim x y]
  | succ P ih =>
    have hu : (univ : Finset (Fin 0 → ι)) = {x} := by
      ext u
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim u x
    rw [runs, hu, each, singleton_val, Multiset.singleton_bind, ih]
    simp only [together, List.ofFn_zero, List.foldr_nil, Multiset.singleton_bind,
      Multiset.map_singleton]
    exact congrArg (fun f : History (P+1) => ({f} : Multiset (History (P+1))))
      (Fin.cons_self_tail (fun _ : Fin (P+1) => ([] : Shape)))

/-- Running the joint program is exactly layering the individual slot
histories, including the cases of no slots or no time steps. -/
theorem runs_together {k : ℕ} (M : Fin k → Program ι) (x y : Fin k → ι) (P : ℕ) :
    runs (together M) x y P = layers (fun i => runs (M i) (x i) (y i) P) := by
  induction k with
  | zero => rw [runs_no_slots, layers, List.ofFn_zero, List.foldr_nil]
  | succ k ih =>
    let T := fun i : Fin k => M i.succ
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
    have h : ∀ a b c d, together M (e (a,b)) (e (c,d)) =
        joinShapes (M 0 a c) (together T b d) := by
      intro a b c d
      simp only [e, Fin.consEquiv_apply, together, List.ofFn_succ, List.foldr_cons,
        Fin.cons_zero, Fin.cons_succ, T]
    have hr := runs_pair (M 0) (together T) (together M) e h
      (x 0) (y 0) (Fin.tail x) (Fin.tail y) P
    simp only [e, Fin.consEquiv_apply, Fin.cons_self_tail] at hr
    rw [hr, ih]
    simp only [layers, List.ofFn_succ, List.foldr_cons, T, Fin.tail]

end Hubbard.RingSeries

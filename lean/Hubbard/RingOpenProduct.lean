module

public import Hubbard.RingCrossing

/-! # Products of open auxiliary traces with a moving origin -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingMarked

theorem Expansion.pullback {n : ℕ} [NeZero n] {p : Model} {B : ℝ} {m : Bool}
    {d : ℕ} {c : ℝ} {ι κ : Type} {F : ι → Chain.Space (2*n)}
    (h : Expansion p B m d c F) (f : κ → ι) :
    Expansion p B m d c (fun b => F (f b)) := by
  induction h with
  | zero => exact Expansion.zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mono _ hd hc h => exact h.mono hd hc
  | atom A q t w ha hd hm hw => exact Expansion.atom A q t (w ∘ f) ha hd hm (fun b => hw (f b))

end Hubbard.Line.RingMarked

namespace Hubbard.RingSeries
open Line RingMarked Fock Finset

variable (p : Model) {n : ℕ} [NeZero n]

def intervalTrace (p : Model) (a : Fin (2*n)) (k : ℕ) :=
  scale n k • Matrix.trace (tiled annihilator p.U a 0 (2*n) k)

def intervalProduct (p : Model) (a : Fin (2*n)) (s : List ℕ) :=
  (s.map (intervalTrace p a)).prod

theorem shift_intervalTrace (a : Fin (2*n)) (k : ℕ) :
    ringShift a (intervalTrace p 0 k) = intervalTrace p a k := by
  simp only [intervalTrace,tiled,read_zero_eq,map_smul,Matrix.trace,Matrix.diag_apply,map_sum,
    ringShift_rebuild]

theorem shift_intervalProduct (a : Fin (2*n)) (s : List ℕ) :
    ringShift a (intervalProduct p 0 s) = intervalProduct p a s := by
  simp only [intervalProduct,map_list_prod,List.map_map,Function.comp_def,shift_intervalTrace]

theorem intervalTrace_expansion (hh : p.h = 0) (hn : 6 ≤ n) (k : ℕ)
    {ι : Type} (a : ι → Fin (2*n)) :
    Expansion p (bound p) false k (2*200^k) (fun b => intervalTrace p (a b) k) := by
  have h := Expansion.sum univ _ (fun i _ => tiled_expansion p hh hn k a (fun _ => 0) i i)
  simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat,intervalTrace,Matrix.trace,
    Matrix.diag_apply,Finset.smul_sum] using h

theorem intervalProduct_expansion (hh : p.h = 0) (hn : 6 ≤ n) (s : List ℕ)
    {ι : Type} (a : ι → Fin (2*n)) :
    Expansion p (bound p) false s.sum (2^s.length * 200^s.sum)
      (fun b => intervalProduct p (a b) s) := by
  induction s with
  | nil => simpa [intervalProduct] using
      (Expansion.one (ι := ι) (p := p) (n := n) (B := bound p))
  | cons k s ih =>
    rw [List.sum_cons,List.length_cons,pow_add (200:ℝ),pow_succ',
      mul_mul_mul_comm (2:ℝ)]
    exact (intervalTrace_expansion p hh hn k a).mul ih

theorem spinCoeff_pow (hh : p.h = 0) (u : ℕ) :
    Expansion p (bound p) false u 1 (fun _ : Unit => spinCoeff n ^ u) := by
  induction u with
  | zero => simp only [pow_zero]; exact Expansion.one
  | succ u ih =>
    rw [pow_succ]
    have he := ih.mul (spin_expansion p (n := n) hh)
    rw [mul_one] at he
    exact he

theorem shift_spinCoeff (a : Fin (2*n)) :
    ringShift a (spinCoeff n) = spinCoeff n := by
  rw [spinCoeff,map_smul]
  exact congrArg (scale n 1 • ·) (ringShift_total_density a .spin)

end Hubbard.RingSeries

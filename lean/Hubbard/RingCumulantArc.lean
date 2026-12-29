module

public import Hubbard.RingCumulantGrowth

/-!
# Minimal circular span in the weighted Gibbs block sum

The block includes the anchored factor at zero. A covering arc is lifted
to an integer interval containing zero, choosing arbitrary representatives
for the remaining positions. Its least length is the circular span.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset RingWindow

variable {n k R : ℕ} {B : ℝ}

def coversBlock (n : ℕ) (f : Fin k → ℤ) (d : ℕ) : Prop :=
  ∃ c : ℤ, c ≤ 0 ∧ 0 ≤ c+d ∧ ∀ i, ∃ y : ℤ, (f i ≡ y [ZMOD (2*(n:ℤ))]) ∧
    c ≤ y ∧ y ≤ c+d

theorem coversBlock_hull (n : ℕ) (f : Fin k → ℤ) :
    ∃ d, coversBlock n f d ∧ (d:ℝ) = ringSpan f := by
  let s := insert 0 (univ.image f)
  have h₀ : (0:ℤ) ∈ s := mem_insert_self ..
  have hs : s.Nonempty := ⟨0,h₀⟩
  have hl := min'_le s _ h₀
  have hu := le_max' s _ h₀
  let d := (s.max' hs - s.min' hs).toNat
  have he : (d:ℤ) = s.max' hs - s.min' hs := Int.toNat_of_nonneg (by omega)
  refine ⟨d,⟨s.min' hs,hl,by omega,?_⟩,?_⟩
  · intro i
    have hi : f i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    refine ⟨f i,Int.ModEq.refl _,min'_le s _ hi,?_⟩
    have := le_max' s _ hi
    omega
  · change (d:ℝ) = (s.max' hs:ℝ) - (s.min' hs:ℝ)
    exact_mod_cast he

theorem coversBlock_exists (n : ℕ) (f : Fin k → ℤ) : ∃ d, coversBlock n f d :=
  let ⟨d,hd,_⟩ := coversBlock_hull n f
  ⟨d,hd⟩

open Classical in
def ringArc (n : ℕ) (f : Fin k → ℤ) := Nat.find (coversBlock_exists n f)

theorem ringArc_spec (n : ℕ) (f : Fin k → ℤ) : coversBlock n f (ringArc n f) := by
  classical
  exact Nat.find_spec (coversBlock_exists n f)

theorem ringArc_min {f : Fin k → ℤ} {d : ℕ} (h : coversBlock n f d) : ringArc n f ≤ d := by
  classical
  exact Nat.find_min' (coversBlock_exists n f) h

theorem ringArc_le_span (n : ℕ) (f : Fin k → ℤ) : (ringArc n f:ℝ) ≤ ringSpan f := by
  obtain ⟨d,hd,he⟩ := coversBlock_hull n f
  exact (Nat.cast_le.mpr (ringArc_min hd)).trans_eq he

theorem ring_ordered_arc_sum (p : Model) {A : Chain.Space (2*n)}
    {X : Fin k → ℤ → Chain.Space (2*n)}
    (hn : 0 < n) (ha : A ∈ evenSupp n (box R : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (hx : ∀ i x, x ∈ offsets n → X i x ∈ evenAlg annihilator (ringShell n x R))
    (hx' : ∀ i x, x ∈ offsets n → ‖X i x‖ ≤ B) :
    ∑ f : Fin k → ↥(offsets n), (1 + (ringArc n (fun i => (f i).val):ℝ)) *
      ‖ordered (ringExpect p) A (fun i => X i (f i).val) univ‖ ≤
      Real.exp (spanGrowth p R B * ((k:ℝ)+1)^2) := by
  refine le_trans ?_ ((ring_ordered_span_sum p hn ha ha' hx hx').trans
    (ringSpanCost_exp p ((norm_nonneg A).trans ha') R k))
  refine sum_le_sum fun f _ => ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (ringArc_le_span _ _)) (norm_nonneg _)

end Hubbard.Line

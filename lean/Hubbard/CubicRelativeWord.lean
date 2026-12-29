module

public import Hubbard.CubicRelative
public import Hubbard.CubicRotatedBlock
import Mathlib.Tactic.FinCases

/-!
# Projected sums of rotated colon products

The two- and three-coordinate bounds include all axis choices and an
optional current at an old site. Each phase-space factor is a square root
of a count of offsets.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {R D ℓ d M N : ℝ} {m g : ℕ}
  {G : OldSites m → Kernel} {H : OldSites m → ℤ → ℤ → ℂ}
  {A B C : ℤ → Block p 2 16}

structure Located (A : ℤ → Block p 2 16) : Prop where
  zero : (A 0).c = 0
  shift : ∀ s, (A 0).shift s = A s

theorem located_spin (hh : p.h = 0) (a : Axis) : Located (sBlock hh a) :=
  ⟨rfl,fun s => by rw [sBlock_shift,zero_add]⟩

theorem located_current (p : Model) (a : Axis) : Located (jBlock p a) :=
  ⟨rfl,fun s => by rw [jBlock_shift,zero_add]⟩

theorem located_K (hh : p.h = 0) : Located (kBlock hh) :=
  ⟨rfl,fun s => by rw [kBlock_shift,zero_add]⟩

theorem located_exceptional (hh : p.h = 0) : Located (exceptional hh) :=
  ⟨rfl,fun s => by rw [exceptional_shift,zero_add]⟩

theorem RelativeScale.pair_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : PairBound ℓ d g H N M) (hA : Located A) (hB : Located B)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relPair D ℓ H (fun x s => attach p b a q (colon₂ (A x) (B s)))‖ ≤
      physicalCost p * Real.sqrt N * M := by
  let S := ![rotBlock hh b (A 0),rotBlock hh b (B 0)]
  let U := fun s : ℤ => ![(0:ℤ),s]
  have hS : ∀ i, (S i).c = 0 := by
    intro i
    fin_cases i
    · exact hA.zero
    · exact hB.zero
  have hw : ∀ s ∈ window 1 ℓ, ∀ i, |(U s i:ℝ)| ≤ 2*ℓ+3 := by
    intro s hs i
    fin_cases i
    · change |((0:ℤ):ℝ)| ≤ _
      simp only [Int.cast_zero,abs_zero]
      linarith [h.width]
    · exact window_bound hs
  have he (s : ℤ) : groupAt S (U s) = orient b (colon₂ (A 0) (B s)) := by
    change colon₂ ((rotBlock hh b (A 0)).shift 0) ((rotBlock hh b (B 0)).shift s) = _
    rw [rotBlock_shift,rotBlock_shift,hA.shift,hB.shift,rot_colon₂ hh]
  have h' := h.offset_bound (window 1 ℓ) U (fun s t => H t 0 s) S hS
    (by decide) (by decide) 0 (fun _ => rfl) hw
    (fun _ _ _ _ _ _ hx => congrFun hx 1) hG.nonneg hG.row hG.count hG.near a q
  simpa only [relPair,attach,he] using h'

theorem RelativeScale.colon_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    (hA : Located A) (hB : Located B) (hC : Located C)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s => attach p b a q (colon₃ (A x) (B r) (C s)))‖ ≤
      physicalCost p * Real.sqrt N * M := by
  let S := ![rotBlock hh b (A 0),rotBlock hh b (B 0),rotBlock hh b (C 0)]
  let U := fun u : ℤ × ℤ => ![0,u.1,u.2]
  have hS : ∀ i, (S i).c = 0 := by
    intro i
    fin_cases i
    · exact hA.zero
    · exact hB.zero
    · exact hC.zero
  have hw : ∀ u ∈ window 1 ℓ ×ˢ window 1 ℓ, ∀ i, |(U u i:ℝ)| ≤ 2*ℓ+3 := by
    intro u hu i
    fin_cases i
    · change |((0:ℤ):ℝ)| ≤ _
      simp only [Int.cast_zero,abs_zero]
      linarith [h.width]
    · exact window_bound (Finset.mem_product.mp hu).1
    · exact window_bound (Finset.mem_product.mp hu).2
  have he (u : ℤ × ℤ) : groupAt S (U u) = orient b (colon₃ (A 0) (B u.1) (C u.2)) := by
    change colon₃ ((rotBlock hh b (A 0)).shift 0) ((rotBlock hh b (B 0)).shift u.1)
      ((rotBlock hh b (C 0)).shift u.2) = _
    rw [rotBlock_shift,rotBlock_shift,rotBlock_shift,hA.shift,hB.shift,hC.shift,rot_colon₃ hh]
  have h' := h.offset_bound (window 1 ℓ ×ˢ window 1 ℓ) U (fun u t => G t 0 u.1 u.2) S hS
    (by decide) (by decide) 0 (fun _ => rfl) hw
    (fun _ _ _ _ _ _ hx => Prod.ext (congrFun hx 1) (congrFun hx 2)) hG.nonneg
    (fun u => hG.row u.1 u.2) hG.count (fun u => hG.near u.1 u.2) a q
  simpa only [relSum,attach,he,Finset.sum_product] using h'

theorem RelativeScale.colon_sub_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    {A' B' C' : ℤ → Block p 2 16}
    (hA : Located A) (hB : Located B) (hC : Located C)
    (hA' : Located A') (hB' : Located B') (hC' : Located C')
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s => attach p b a q
        (colon₃ (A x) (B r) (C s) - colon₃ (A' x) (B' r) (C' s)))‖ ≤
      2 * physicalCost p * Real.sqrt N * M := by
  simp only [relSum,attach,map_sub,sub_mul,smul_sub,Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans ((add_le_add
    (h.colon_bound hh hG hA hB hC b a q) (h.colon_bound hh hG hA' hB' hC' b a q)).trans_eq ?_)
  ring

theorem RelativeScale.spin_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s => attach p b a q (spinTriple hh x r s))‖ ≤
      2 * physicalCost p * Real.sqrt N * M :=
  h.colon_sub_bound hh hG (located_spin hh .x) (located_spin hh .y) (located_spin hh .y)
    (located_spin hh .y) (located_spin hh .x) (located_spin hh .y) b a q

theorem RelativeScale.js_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s => attach p b a q (jsTriple hh s x r))‖ ≤
      2 * physicalCost p * Real.sqrt N * M :=
  h.colon_sub_bound hh hG (located_current p .x) (located_spin hh .y) (located_spin hh .y)
    (located_current p .y) (located_spin hh .x) (located_spin hh .y) b a q

end Hubbard.Line.Cubic

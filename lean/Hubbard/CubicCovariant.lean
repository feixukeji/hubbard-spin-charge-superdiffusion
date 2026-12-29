module

public import Hubbard.CubicTransversal
public import Hubbard.CubicColonSum

/-!
# Translation covariance of the actual cubic words

The exceptional double contact is translated as a single centred block.
No reordering is done at overlapping sites.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open CARTrace Many

variable {p : Model} {m w : ℕ} {M : ℝ}

theorem sBlock_shift (hh : p.h = 0) (a : Axis) (i x : ℤ) :
    (sBlock hh a i).shift x = sBlock hh a (i+x) := by
  simp only [sBlock,Block.shift,translate_spinAxis]

theorem jBlock_shift (p : Model) (a : Axis) (i x : ℤ) :
    (jBlock p a i).shift x = jBlock p a (i+x) := by
  simp only [jBlock,Block.shift,translate_currentAxis]

theorem kBlock_shift (hh : p.h = 0) (i x : ℤ) :
    (kBlock hh i).shift x = kBlock hh (i+x) := by
  simp only [kBlock,Block.shift,translate_KOp]

theorem exceptional_shift (hh : p.h = 0) (i x : ℤ) :
    (exceptional hh i).shift x = exceptional hh (i+x) := by
  simp only [exceptional,Block.shift,crossCurrent,jordan,COp_eq_axis,map_smul,
    map_add,map_mul,map_sub,translate_spinAxis,translate_currentAxis,
    show i+1+x = i+x+1 by omega]

theorem shift_colon₂ (a b : Block p w M) (x : ℤ) :
    translate x (colon₂ a b) = colon₂ (a.shift x) (b.shift x) := by
  simp only [colon₂,Block.shift,map_smul,map_add,translate_raw₂]

theorem shift_colon₃ (a b c : Block p w M) (x : ℤ) :
    translate x (colon₃ a b c) = colon₃ (a.shift x) (b.shift x) (c.shift x) := by
  simp only [colon₃,Block.shift,map_smul,map_add,translate_raw₃]

theorem local₂ (a b : Block p w M) : colon₂ a b ∈ alg annihilate Set.univ :=
  evenAlg_le (colon_even ![a,b] (fun _ => Set.subset_univ _))

theorem local₃ (a b c : Block p w M) : colon₃ a b c ∈ alg annihilate Set.univ :=
  evenAlg_le (colon_even ![a,b,c] (fun _ => Set.subset_univ _))

def attach (p : Model) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m))
    (X : ChainAlg) (t : OldSites m) :=
  project p (orient b X * spinWord p a q t)

theorem attach_translate (p : Model) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m))
    {X Y : ChainAlg} {x : ℤ} (t : OldSites m)
    (hx : X ∈ alg annihilate Set.univ) (hy : translate x X = Y) :
    attach p b a q Y (shifted t x) = attach p b a q X t := by
  rw [← hy,attach,orient_translate]
  exact project_word p a q t x (orient_alg _ hx)

variable (hh : p.h = 0) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m))

theorem spin_covariant : Covariant (fun x y z => attach p b a q (spinTriple hh x y z)) := by
  intro x r s t
  refine attach_translate _ _ _ _ _ (sub_mem (local₃ _ _ _) (local₃ _ _ _)) ?_
  simp only [spinTriple,map_sub,shift_colon₃,sBlock_shift,zero_add,add_comm r x,add_comm s x]

theorem js_covariant : Covariant (fun x y z => attach p b a q (jsTriple hh z x y)) := by
  intro x r s t
  refine attach_translate _ _ _ _ _ (sub_mem (local₃ _ _ _) (local₃ _ _ _)) ?_
  simp only [jsTriple,map_sub,shift_colon₃,sBlock_shift,jBlock_shift,zero_add,add_comm r x,add_comm s x]

theorem last_covariant : Covariant (fun x y z => attach p b a q (lastTriple hh y z x)) := by
  intro x r s t
  refine attach_translate _ _ _ _ _ ?_ ?_
  · unfold lastTriple
    split
    · exact alg_mono (Set.subset_univ _) (evenAlg_le (exceptional hh _).local_even)
    · exact sub_mem (local₃ _ _ _) (local₃ _ _ _)
  · have he : translate x (exceptional hh 0).op = (exceptional hh x).op := by
      change ((exceptional hh 0).shift x).op = _
      rw [exceptional_shift,zero_add]
    simp only [lastTriple,zero_add,add_eq_left,add_right_inj,apply_ite (translate x),he,
      map_sub,shift_colon₃,sBlock_shift,jBlock_shift,add_comm r x,add_comm s x]

theorem jSpin_covariant :
    Covariant₂ (fun x k => attach p b a q (colon₂ (jBlock p .z x) (sBlock hh .y k))) := by
  intro x s t
  refine attach_translate _ _ _ _ _ (local₂ _ _) ?_
  simp only [shift_colon₂,sBlock_shift,jBlock_shift,zero_add,add_comm s x]

theorem kSpin_covariant :
    Covariant₂ (fun x k => attach p b a q (colon₂ (kBlock hh x) (sBlock hh .y k))) := by
  intro x s t
  refine attach_translate _ _ _ _ _ (local₂ _ _) ?_
  simp only [shift_colon₂,sBlock_shift,kBlock_shift,zero_add,add_comm s x]

theorem jCurrent_covariant (p : Model) :
    Covariant₂ (fun x k => attach p b a q (colon₂ (jBlock p .z x) (jBlock p .y k))) := by
  intro x s t
  refine attach_translate _ _ _ _ _ (local₂ _ _) ?_
  simp only [shift_colon₂,jBlock_shift,zero_add,add_comm s x]

end Hubbard.Line.Cubic

module

public import Hubbard.CubicRelativeWord

/-!
# A current whose two endpoints coincide with the two spin positions

The double contact is a single local observable. On its support the
two offsets are forced, so replacing three sites by one costs no
multiplicity factor.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {R D ℓ d M N : ℝ} {m g : ℕ} {G : OldSites m → Kernel}

def restrictTriple (P : ℤ → ℤ → Prop) [DecidableRel P] (G : OldSites m → Kernel)
    (t : OldSites m) : Kernel :=
  fun x r s => if P r s then G t x r s else 0

theorem restrictTriple_nonzero {P : ℤ → ℤ → Prop} [DecidableRel P]
    {r s : ℤ} {t : OldSites m} (h : restrictTriple P G t 0 r s ≠ 0) :
    P r s ∧ G t 0 r s ≠ 0 := by
  by_cases he : P r s
  · exact ⟨he,by simpa only [restrictTriple,ite_eq_left he] using h⟩
  · exact False.elim (h (ite_eq_right he))

theorem TripleBound.restrict (h : TripleBound ℓ d g G N M)
    (P : ℤ → ℤ → Prop) [DecidableRel P] :
    TripleBound ℓ d g (restrictTriple P G) N M := by
  refine ⟨h.nonneg,?_,?_,fun r s t ht => h.near r s t (restrictTriple_nonzero ht).2⟩
  · intro r s B
    by_cases he : P r s
    · simpa only [restrictTriple,ite_eq_left he] using h.row r s B
    · simp [restrictTriple,he,sq_nonneg]
  · intro T hT ht
    apply h.count _ hT
    intro u hu
    obtain ⟨t,ht'⟩ := ht u hu
    exact ⟨t,(restrictTriple_nonzero ht').2⟩

def doubleContact (r s : ℤ) : Prop := r = 0 ∧ s = 1

instance : DecidableRel doubleContact :=
  fun _ _ => inferInstanceAs (Decidable (_ = (0:ℤ) ∧ _ = (1:ℤ)))

theorem RelativeScale.contact_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ (restrictTriple doubleContact G)
      (fun x _ _ => attach p b a q (exceptional hh x).op)‖ ≤
      physicalCost p * Real.sqrt N * M := by
  let S := fun _ : Fin 1 => rotBlock hh b (exceptional hh 0)
  let U := fun _ : ℤ × ℤ => fun _ : Fin 1 => (0:ℤ)
  let W := fun (u : ℤ × ℤ) t => restrictTriple doubleContact G t 0 u.1 u.2
  have hi : ∀ u v t y, W u t ≠ 0 → W v y ≠ 0 → U u = U v → u = v := by
    intro u v t y hu hv _
    obtain ⟨⟨h₁,h₂⟩,_⟩ := restrictTriple_nonzero hu
    obtain ⟨⟨h₃,h₄⟩,_⟩ := restrictTriple_nonzero hv
    exact Prod.ext (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  have hw : ∀ u ∈ window 1 ℓ ×ˢ window 1 ℓ, ∀ i, |(U u i:ℝ)| ≤ 2*ℓ+3 := by
    intro u _ i
    simp only [U,Int.cast_zero,abs_zero]
    linarith [h.width]
  have hf := hG.restrict doubleContact
  have hn : ∀ u t, W u t ≠ 0 → Nearby g (d-2*ℓ-3) t (U u) := by
    intro u t hu
    have h' := hf.near u.1 u.2 t hu
    exact ⟨h'.1,fun i _ => h'.2 i 0⟩
  have he (u : ℤ × ℤ) : groupAt S (U u) = orient b (exceptional hh 0).op := by
    change ((rotBlock hh b (exceptional hh 0)).shift 0).op = _
    rw [rotBlock_shift,exceptional_shift,zero_add]
    rfl
  have h' := h.offset_bound (window 1 ℓ ×ˢ window 1 ℓ) U W S (fun _ => rfl)
    le_rfl (by decide) 0 (fun _ => rfl) hw hi hf.nonneg (fun u => hf.row u.1 u.2)
    hf.count hn a q
  simpa only [relSum,attach,he,Finset.sum_product,W] using h'

theorem colon_cycle (A B C : Block p 2 16) :
    colon₃ A B C = colon₃ C A B := by
  unfold colon₃
  congr 1
  ac_rfl

theorem RelativeScale.last_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s => attach p b a q (lastTriple hh r s x))‖ ≤
      3 * physicalCost p * Real.sqrt N * M := by
  have h₁ := h.contact_bound hh hG b a q
  have h₂ := h.colon_sub_bound hh (hG.restrict (fun r s => ¬ doubleContact r s))
    (located_current p .y) (located_spin hh .x) (located_spin hh .y)
    (located_current p .y) (located_spin hh .y) (located_spin hh .x) b a q
  refine le_trans (le_of_eq (congrArg norm ?_))
    ((norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  simp only [relSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  by_cases he : doubleContact r s
  · simp only [lastTriple,zero_add,restrictTriple,doubleContact] at he ⊢
    simp [he]
  · have he' : ¬ (r = 0 ∧ s = 1) := he
    simp only [lastTriple,zero_add,ite_eq_right he',restrictTriple,ite_eq_right he,
      ite_eq_left he,zero_smul,zero_add]
    rw [colon_cycle (sBlock hh .x r),colon_cycle (sBlock hh .y r)]

end Hubbard.Line.Cubic

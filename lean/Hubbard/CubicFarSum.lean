module

public import Hubbard.CubicFarLocal
public import Hubbard.CubicReindex

/-!
# Summing the discarded contractions over a common transversal

The loss in the two contracted coordinates is included in the count.
No spacing or ordering is imposed on the old sites in this estimate.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m n L : ℕ} {D ℓ M : ℝ} {G : OldSites m → Kernel}

def farTotal (p : Model) (m L n : ℕ) :=
  (2*(L:ℝ)+1)^(m+2) * farCost p m L n

theorem farTotal_nonneg (p : Model) (m L n : ℕ) : 0 ≤ farTotal p m L n :=
  mul_nonneg (by positivity) (farCost_nonneg ..)

theorem far_window (hD : 0 ≤ D) (hL : D+(2*ℓ+3) ≤ (L:ℝ)) :
    window 1 ℓ ⊆ Finset.Icc (-(L:ℤ)) (L:ℤ) := by
  have hh : ⌈1+2*ℓ⌉ ≤ (L:ℤ)-1 := by
    apply Int.ceil_le.mpr
    push_cast
    linarith
  intro x hx
  rw [window,Finset.mem_Icc] at hx
  rw [Finset.mem_Icc]
  omega

theorem far_box (m : ℕ) (hL : D+(2*ℓ+3) ≤ (L:ℝ)) :
    box m (D+(2*ℓ+3)) ⊆ Fintype.piFinset
      (fun _ : Fin m => Finset.Icc (-(L:ℤ)) (L:ℤ)) := by
  have hh : ⌈D+(2*ℓ+3)⌉ ≤ (L:ℤ) := Int.ceil_le.mpr (by simpa using hL)
  intro t ht
  rw [box,Fintype.mem_piFinset] at ht
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := Finset.mem_Icc.mp (ht i)
  rw [Finset.mem_Icc]
  omega

theorem far_sum_le (hD : 0 ≤ D) (hL : D+(2*ℓ+3) ≤ (L:ℝ)) (hM : 0 ≤ M)
    (hG : ∀ r s t, ‖G t 0 r s‖ ≤ M)
    (v u : ℤ → ℤ → ℤ → OldSites m → LineHilbert p)
    (he : ∀ r s t, G t 0 r s ≠ 0 → r.natAbs ≤ L → (∀ i, (t i).natAbs ≤ L) →
      ‖v 0 r s t - u 0 r s t‖ ≤ farCost p m L n) :
    ‖relSum D ℓ G v - relSum D ℓ G u‖ ≤ farTotal p m L n * M := by
  have hw := far_window hD hL
  have hb := far_box m hL
  have hc : (Finset.Icc (-(L:ℤ)) (L:ℤ)).card = 2*L+1 := by rw [Int.card_Icc]; omega
  have hw' : ((window 1 ℓ).card : ℝ) ≤ 2*(L:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hw).trans_eq hc
  have hb' : ((box m (D+(2*ℓ+3))).card : ℝ) ≤ (2*(L:ℝ)+1)^m := by
    have h := Finset.card_le_card hb
    rw [Fintype.card_piFinset,Finset.prod_const,hc,Finset.card_univ,Fintype.card_fin] at h
    exact_mod_cast h
  have hp := farCost_nonneg p m L n
  simp only [relSum,← Finset.sum_sub_distrib,← smul_sub]
  calc
    _ ≤ ∑ _r ∈ window 1 ℓ, ∑ _s ∈ window 1 ℓ, ∑ _t ∈ box m (D+(2*ℓ+3)),
        M * farCost p m L n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)))
      by_cases hn : G t 0 r s = 0
      · rw [hn,zero_smul,norm_zero]
        positivity
      rw [norm_smul]
      apply mul_le_mul (hG _ _ _) _ (norm_nonneg _) hM
      apply he _ _ _ hn
      · have := Finset.mem_Icc.mp (hw hr)
        omega
      · intro i
        have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (hb ht)) i)
        omega
    _ ≤ (2*(L:ℝ)+1) * ((2*(L:ℝ)+1) * ((2*(L:ℝ)+1)^m * (M * farCost p m L n))) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by rw [farTotal,pow_add]; ring

theorem spin_far_sum (hh : p.h = 0) (hD : 0 ≤ D) (hL : D+(2*ℓ+3) ≤ (L:ℝ))
    (hM : 0 ≤ M) (hG : ∀ r s t, ‖G t 0 r s‖ ≤ M)
    (hg : ∀ r s t, G t 0 r s ≠ 0 → 0 < r ∧ (n:ℝ) ≤ minGap 0 r s)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s t =>
        project p (orient b (spinTriple hh x r s) * spinWord p a q t)) -
      relSum D ℓ G (fun x r s t =>
        project p (orient b (crossSpin x r s) * spinWord p a q t))‖ ≤ farTotal p m L n * M := by
  refine far_sum_le hD hL hM hG _ _ ?_
  intro r s t h hr ht
  obtain ⟨hpos,hgap⟩ := hg r s t h
  obtain ⟨_,hs,hd⟩ := gap_offsets hgap
  exact project_spin_far hh b a q ht hr hpos hs hd

theorem js_far_sum (hh : p.h = 0) (hD : 0 ≤ D) (hL : D+(2*ℓ+3) ≤ (L:ℝ))
    (hM : 0 ≤ M) (hG : ∀ r s t, ‖G t 0 r s‖ ≤ M)
    (hg : ∀ r s t, G t 0 r s ≠ 0 → r ≠ 0 ∧ r ≠ 1 ∧ (n:ℝ) ≤ minGap 0 r s)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ G (fun x r s t =>
        project p (orient b (jsTriple hh s x r) * spinWord p a q t)) -
      relSum D ℓ G (fun x r s t =>
        project p (orient b (jsSpin s x r) * spinWord p a q t))‖ ≤ farTotal p m L n * M := by
  refine far_sum_le hD hL hM hG _ _ ?_
  intro r s t h _ ht
  obtain ⟨h0,h1,hgap⟩ := hg r s t h
  exact project_js_far hh b a q ht h0 h1 (gap_offsets hgap).2.2

theorem last_far_sum (hh : p.h = 0) (D ℓ : ℝ) (hg : ∀ r s t, G t 0 r s ≠ 0 → r < s)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    relSum D ℓ G (fun x r s t =>
        project p (orient b (lastTriple hh r s x) * spinWord p a q t)) =
      relSum D ℓ G (fun x r s t =>
        project p (orient b (crossCurrent r s x) * spinWord p a q t)) := by
  unfold relSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  by_cases h : G t 0 r s = 0
  · rw [h,zero_smul,zero_smul]
  · simp only [lastTriple_eq hh (hg _ _ _ h)]

end Hubbard.Line.Cubic

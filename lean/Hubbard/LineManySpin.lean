module

public import Hubbard.LineManyWord
public import Hubbard.ManyPair

/-!
# The ordinary sites in a separated word

A mark replaces one normalised spin with a physical current. The cost of
the ordinary spin pairs is one per site, including all their translations.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

variable {l : ℕ} (p : Model)

def siteNorm := 2 + 2 * ‖Cubic.oldScale p‖

theorem one_le_siteNorm : 1 ≤ siteNorm p := by
  unfold siteNorm
  linarith [norm_nonneg (Cubic.oldScale p)]

def site (a : Fin l → Axis) (q : Option (Fin l)) (i : Fin l) (x : ℤ) : ChainAlg :=
  if q = some i then currentAxis (a i) x else oldSpin p (a i) x

def siteCost (q : Option (Fin l)) (i : Fin l) : ℝ :=
  if q = some i then currentCost p else 1

variable (hf : p.h = 0) (a : Fin l → Axis) (q : Option (Fin l))

theorem translate_site (i : Fin l) (x z : ℤ) :
    translate z (site p a q i x) = site p a q i (x+z) := by
  by_cases he : q = some i <;> simp [site,he,oldSpin]

theorem site_mem (i : Fin l) (x : ℤ) :
    site p a q i x ∈ evenAlg annihilate (around x 1) := by
  unfold site
  split
  · exact currentAxis_even _ _
  · exact (evenAlg _ _).smul_mem (spinAxis_even _ _) _

include hf in
theorem site_mean (i : Fin l) (x : ℤ) : state p (site p a q i x) = 0 := by
  unfold site
  split
  · exact state_currentAxis .. 
  · rw [oldSpin,map_smul,state_spinAxis _ _ _ hf,smul_zero]

theorem site_bound (i : Fin l) (x : ℤ) : ‖site p a q i x‖ ≤ siteNorm p := by
  unfold site siteNorm
  split
  · exact (norm_currentAxis_le _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [oldSpin,norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_spinAxis_le _ _) (norm_nonneg _)).trans
      (by linarith)

def siteBlock (hf : p.h = 0) (a : Fin l → Axis) (q : Option (Fin l))
    (x : Fin l → ℤ) (i : Fin l) : Block p 1 (siteNorm p) :=
  ⟨x i,site p a q i (x i),site_mem p a q i (x i),
    site_mean p hf a q i (x i),site_bound p a q i (x i)⟩

include hf in
theorem site_sum (i : Fin l) (x : ℤ) (t : Finset ℤ) :
    (∑ y ∈ t, ‖state p (star (site p a q i x) * site p a q i y)‖) ≤ siteCost p q i := by
  by_cases h : q = some i
  · simpa only [site,siteCost,h,ite_true] using sum_currentAxis p (a i) x t
  · simpa only [site,siteCost,ite_eq_right h] using sum_oldSpin p hf (a i) x t

theorem prod_siteCost : (∏ i, siteCost p q i) ≤ currentCost p := by
  cases q with
  | none => simpa [siteCost] using one_le_currentCost p
  | some j =>
    rw [Finset.prod_eq_single j]
    · simp only [siteCost,ite_true,le_refl]
    · intro i _ h
      simp [siteCost,h.symm]
    · simp

def spinWord (a : Fin l → Axis) (q : Option (Fin l)) (x : Fin l → ℤ) : ChainAlg :=
  (List.ofFn fun i => site p a q i (x i)).prod

theorem spinWord_old (x : Fin l → ℤ) :
    spinWord p a none x = Cubic.old (Cubic.oldScale p) (List.ofFn fun i => (a i, x i)) := by
  induction l with
  | zero => simp [spinWord,Cubic.old]
  | succ l ih =>
    simp only [spinWord,List.ofFn_succ,List.prod_cons,Cubic.old]
    exact congrArg ((Cubic.oldScale p • spinAxis (a 0) (x 0)) * ·)
      (ih (fun i => a i.succ) (fun i => x i.succ))

end Hubbard.Line.Many
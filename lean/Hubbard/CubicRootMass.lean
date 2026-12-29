module

public import Hubbard.CubicMass

/-!
# The single-site root has mass one at every positive radius
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] {σ : ℝ}

theorem constant_majorant (ι : Type) [Fintype ι] (hσ : 0 < σ) :
    MassBound σ (fun w : List ι => if w.length = 0 then 1 else 0) 1 := by
  let A (w : List ι) : ℝ := if w.length = 0 then 1 else 0
  have he : charge σ A = fun n => if n = 0 then (1:ℝ) else 0 := by
    funext n
    rw [charge,rowSum_length (fun k => if k = 0 then (1:ℝ) else 0)]
    by_cases hn : n = 0 <;> simp [hn,factor]
  refine ⟨hσ,fun w => by split <;> norm_num,?_,?_⟩
  · change Summable (charge σ A)
    rw [he]
    exact summable_of_ne_finset_zero (s := {0}) (by simp +contextual)
  · change (∑' n, charge σ A n) ≤ 1
    rw [he]
    simp

theorem CoeffBound.one [DecidableEq ι] [Subsingleton ι] (a : ι) (hσ : 0 < σ) :
    CoeffBound a σ (fun _ => 1) 1 := by
  refine ⟨contDiff_const,fun _ _ => rfl,_,constant_majorant ι hσ,fun w => ?_⟩
  by_cases hw : w = []
  · subst w
    refine ⟨by simp,fun s hs ξ => ?_⟩
    have h : s ⊆ {0} := by
      intro x hx
      exact Finset.mem_singleton.mpr (funext fun i => by rw [Subsingleton.elim i a]; exact hs x hx)
    have hc : (s.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_one.mpr
      (fun x hx y hy => (Finset.mem_singleton.mp (h hx)).trans
        (Finset.mem_singleton.mp (h hy)).symm))
    simpa using hc
  · rw [jet_const _ _ hw,ite_eq_right (by simpa using hw)]
    exact gridBound_zero a

end Hubbard.Line.Cubic

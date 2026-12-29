module

public import Hubbard.CubicLeading
public import Hubbard.CubicPhysical
public import Hubbard.CubicOrderedBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice estimates with the three new sites held fixed

We fix real positions, not necessarily lattice points. The old variables
range over every finite sample. Differentiating in one new site moves
the old current's argument by exactly a third of that displacement.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {m : ℕ} {f : Profile m} {M N L : ℝ}

abbrev FullProfile (m : ℕ) := (Fin 3 ⊕ Fin m → ℝ) → ℝ

def freeze (w : Triple) (H : FullProfile m) : Profile m :=
  fun x => H (Sum.elim w (x ∘ some))

theorem GridBound.freeze_insert (hf : GridBound none f M) (h : Triple → ℝ) (w : Triple) :
    GridBound none (freeze w (Cubic.insertTriple h f)) (|h w| * M) := by
  let B : Profile m := fun x => f (fun i => i.elim (bary w) (x ∘ some))
  have hb : GridBound none B M := by
    refine ⟨hf.nonneg,fun s hs ξ => ?_⟩
    let η := fun i : Option (Fin m) => i.elim (bary w) (ξ ∘ some)
    refine le_trans (le_of_eq ?_) (hf.bound s hs η)
    refine Finset.sum_congr rfl fun x hx => ?_
    have he : sample x η = fun i => i.elim (bary w) (sample x ξ ∘ some) := by
      funext i
      cases i <;> simp [sample,η,hs x hx]
    rw [he]
  exact hb.smul (h w)

theorem freeze_add (w : Triple) (H G : FullProfile m) :
    freeze w (H+G) = freeze w H + freeze w G := rfl

theorem freeze_smul (w : Triple) (H : FullProfile m) (c : ℝ) :
    freeze w (c • H) = c • freeze w H := rfl

theorem GridBound.freeze_derivative (hf : GridBound none f M)
    (hdf : GridBound none (partialAt none f) N) (hs : ContDiff ℝ ∞ f)
    {h : Triple → ℝ} (hh : ContDiff ℝ ∞ h) (w : Triple) (i : Fin 3) :
    GridBound none (freeze w (partialAt (.inl i) (Cubic.insertTriple h f)))
      (|partialAt i h w| * M + (1/3) * (|h w| * N)) := by
  rw [partialAt_insert_inl hh hs,freeze_add,freeze_smul]
  have h₁ := (hf.freeze_insert (partialAt i h) w).add
    ((hdf.freeze_insert h w).smul (1/3))
  rwa [abs_of_pos (by norm_num : 0 < (1/3:ℝ))] at h₁

theorem GridBound.freeze_second (hf : GridBound none f M)
    (hdf : GridBound none (partialAt none f) N)
    (hdd : GridBound none (partialAt none (partialAt none f)) L) (hs : ContDiff ℝ ∞ f)
    {h : Triple → ℝ} (hh : ContDiff ℝ ∞ h) (w : Triple) (i : Fin 3) :
    GridBound none (freeze w (partialAt (.inl i) (partialAt (.inl i) (Cubic.insertTriple h f))))
      ((|partialAt i (partialAt i h) w| * M + (1/3) * (|partialAt i h w| * N)) +
        (1/3) * (|partialAt i h w| * N + (1/3) * (|h w| * L))) := by
  have hd := partialAt_smooth hh i
  have he := partialAt_smooth hs none
  have hj := insertTriple_smooth hh he
  have hj' : ContDiff ℝ ∞ ((1/3:ℝ) • Cubic.insertTriple h (partialAt none f)) := contDiff_const.mul hj
  rw [partialAt_insert_inl hh hs,partialAt_add (insertTriple_smooth hd hs) hj',
    partialAt_smul hj,freeze_add,freeze_smul]
  have h₁ := (hf.freeze_derivative hdf hs hd w i).add
    ((hdf.freeze_derivative hdd he hh w i).smul (1/3))
  rwa [abs_of_pos (by norm_num : 0 < (1/3:ℝ))] at h₁

variable {H : FullProfile m}

theorem freeze_deriv (hs : ContDiff ℝ ∞ H) (i : Fin 3) (w : Triple)
    (x : Option (Fin m) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => freeze (stepCoord i u w) H x)
      (freeze (stepCoord i t w) (partialAt (.inl i) H) x) t := by
  have he (u : ℝ) : Sum.elim (stepCoord i u w) (x ∘ some) =
      stepCoord (.inl i) u (Sum.elim w (x ∘ some)) := by
    funext j
    cases j <;> simp [stepCoord,Pi.single_apply]
  simp only [freeze, he]
  exact stepCoord_deriv hs _ _ _

theorem freeze_difference (hs : ContDiff ℝ ∞ H) (i : Fin 3) (w : Triple) (r : ℝ)
    (h : ∀ u, GridBound none (freeze u (partialAt (.inl i) H)) M) :
    GridBound none (fun x => freeze (stepCoord i r w) H x - freeze w H x) (|r| * M) := by
  simpa only [stepCoord_zero] using grid_diff_path none
    (fun u => freeze (stepCoord i u w) H)
    (fun u => freeze (stepCoord i u w) (partialAt (.inl i) H)) r
    (fun t x => freeze_deriv hs i w x t) (fun _ _ => h _)

theorem freeze_remainder (hs : ContDiff ℝ ∞ H) (i : Fin 3) (w : Triple)
    (h : ∀ u, GridBound none (freeze u (partialAt (.inl i) (partialAt (.inl i) H))) M) :
    GridBound none (fun x => freeze (stepCoord i 1 w) H x - freeze w H x -
      freeze w (partialAt (.inl i) H) x) M := by
  let J := partialAt (.inl i) H
  let F := fun u x => freeze (stepCoord i u w) H x - freeze w H x - u * freeze w J x
  let D := fun u x => freeze (stepCoord i u w) J x - freeze w J x
  have hd (t : ℝ) (x : Option (Fin m) → ℝ) : HasDerivAt (fun u => F u x) (D t x) t := by
    have hh := (((freeze_deriv hs i w x t).sub_const (freeze w H x)).sub
      ((hasDerivAt_id' t).mul_const (freeze w J x)))
    rw [one_mul] at hh
    exact hh
  have hb (t : ℝ) (ht : t ∈ Set.uIcc 0 1) : GridBound none (D t) M := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine (freeze_difference (partialAt_smooth hs _) i w t h).mono ?_
    rw [abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (h w).nonneg ht.2
  have h₀ : ∀ x, F 0 x = 0 := by simp [F]
  simpa only [h₀,sub_zero,abs_one,one_mul,F,J,stepCoord_zero,zero_mul,sub_self] using
    grid_diff_path none F D 1 hd hb

end Hubbard.Line.Cubic

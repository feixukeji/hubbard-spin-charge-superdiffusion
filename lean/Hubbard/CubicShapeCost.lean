module

public import Hubbard.CubicFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First and second derivative costs at fixed offsets

A single constant controls every width up to the incoming scale.
The old-site costs are summed before any scale comparison.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ M d ℓ C ρ : ℝ}
  {a : ι} {g : (ι → ℝ) → ℝ} {m : ℕ} {f : Profile m}

theorem CoeffBound.first_at (h : CoeffBound a σ g M) (i : ι) :
    GridBound a (partialAt i g) (M/σ) := by
  obtain ⟨v,hv,hc⟩ := h.first
  exact (hv i).mono ((Finset.single_le_sum (f := v) (fun j _ => (hv j).nonneg)
    (Finset.mem_univ i)).trans hc)

theorem CoeffBound.second_at (h : CoeffBound a σ g M) (i j : ι) :
    GridBound a (partialAt j (partialAt i g)) (4*M/σ^2) := by
  obtain ⟨v,hv,hc⟩ := h.second
  refine (hv i j).mono ((Finset.single_le_sum (f := v i) (fun k _ => (hv i k).nonneg)
    (Finset.mem_univ j)).trans ?_)
  exact (Finset.single_le_sum (f := fun i => ∑ j, v i j)
    (fun k _ => Finset.sum_nonneg (fun l _ => (hv k l).nonneg)) (Finset.mem_univ i)).trans hc

theorem CoeffBound.diagonal (h : CoeffBound a σ g M) :
    ∃ v : ι → ℝ, (∀ i, GridBound a (partialAt i (partialAt i g)) (v i)) ∧
      ∑ i, v i ≤ 4*M/σ^2 := by
  obtain ⟨v,hv,hc⟩ := h.second
  exact ⟨fun i => v i i,fun i => hv _ _,(Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := v i) (fun k _ => (hv i k).nonneg)
      (Finset.mem_univ i)).trans hc⟩

theorem phiTriple_unit (ℓ : ℝ) (w : Triple) : |phiTriple ℓ w| ≤ 1 := by
  simp only [phiTriple,coordCut,Pi.mul_apply,abs_mul]
  have h := gevreyCutoff_cutoff.bounded
  have h' {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u| * |v| ≤ 1 :=
    (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  exact (mul_le_of_le_one_right (by positivity) (h _)).trans (h' (h _) (h _))

structure ShapeCost (C : ℝ) : Prop where
  pos : 0 < C
  first : ∀ {ℓ : ℝ}, 0 < ℓ → ∀ i w, |partialAt i (phiTriple ℓ) w| ≤ C / ℓ
  second : ∀ {ℓ : ℝ}, 0 < ℓ → ∀ i w,
    |partialAt i (partialAt i (phiTriple ℓ)) w| ≤ C / ℓ^2

theorem shapeCost_exists : ∃ C : ℝ, ShapeCost C := by
  obtain ⟨C,hC,h⟩ := gevreyCutoff_bound
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨4*C^4 + 64*C^5,by positivity,?_,?_⟩
  · intro ℓ hℓ i w
    have h₁ := (phiTriple_jetBound hC h hℓ).bound [i] w
    norm_num [Nat.factorial] at h₁
    refine h₁.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 64*C^5)) hℓ.le))
    ring
  · intro ℓ hℓ i w
    have h₂ := (phiTriple_jetBound hC h hℓ).bound [i,i] w
    norm_num [Nat.factorial] at h₂
    refine h₂.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 4*C^4)) (sq_nonneg ℓ)))
    ring

def rawProfile (ℓ : ℝ) (f : Profile m) : FullProfile m := insertTriple (phiTriple ℓ) f

def firstCost (C ρ : ℝ) := C + (1/3) * ρ⁻¹

def secondCost (C ρ : ℝ) := (C + (1/3) * (C*ρ⁻¹)) +
  (1/3) * (C*ρ⁻¹ + (1/3) * (4 * (ρ⁻¹)^2))

theorem ShapeCost.first_pos (h : ShapeCost C) (hρ : 0 < ρ) : 0 < firstCost C ρ := by
  have hc := h.pos
  unfold firstCost
  positivity

theorem ShapeCost.second_pos (h : ShapeCost C) (hρ : 0 < ρ) : 0 < secondCost C ρ := by
  have hc := h.pos
  unfold secondCost
  positivity

theorem ShapeCost.first_grid (h : ShapeCost C) (hρ : 0 < ρ) (hl : 0 < ℓ) (hd : ℓ ≤ d)
    (hf : CoeffBound none (ρ*d) f M) (i : Fin 3) (w : Triple) :
    GridBound none (freeze w (partialAt (.inl i) (rawProfile ℓ f))) (firstCost C ρ * M / ℓ) := by
  have hm := hf.nonneg
  have hc := h.pos
  have hh := hl.trans_le hd
  have h₁ := (hf.first_at none).mono (div_le_div_of_nonneg_left hm
    (mul_pos hρ hl) (mul_le_mul_of_nonneg_left hd hρ.le))
  refine (hf.grid.freeze_derivative h₁ hf.smooth (phiTriple_smooth ℓ) w i).mono ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (h.first hl i w) hm)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phiTriple_unit ℓ w)
      h₁.nonneg) (by norm_num : 0 ≤ (1/3:ℝ)))).trans_eq ?_
  unfold firstCost
  field_simp

theorem ShapeCost.second_grid (h : ShapeCost C) (hρ : 0 < ρ) (hl : 0 < ℓ) (hd : ℓ ≤ d)
    (hf : CoeffBound none (ρ*d) f M) (i : Fin 3) (w : Triple) :
    GridBound none (freeze w (partialAt (.inl i) (partialAt (.inl i) (rawProfile ℓ f))))
      (secondCost C ρ * M / ℓ^2) := by
  have hm := hf.nonneg
  have hc := h.pos
  have hh := hl.trans_le hd
  have h₀ := mul_le_mul_of_nonneg_left hd hρ.le
  have h₁ := (hf.first_at none).mono (div_le_div_of_nonneg_left hm (mul_pos hρ hl) h₀)
  have h₂ := (hf.second_at none none).mono (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (mul_pos hρ hl) 2) (pow_le_pow_left₀ (mul_pos hρ hl).le h₀ _))
  refine (hf.grid.freeze_second h₁ h₂ hf.smooth (phiTriple_smooth ℓ) w i).mono ?_
  have ht : (0:ℝ) ≤ 1/3 := by norm_num
  have he := mul_le_mul_of_nonneg_right (h.first hl i w) h₁.nonneg
  have hx := mul_le_mul_of_nonneg_right (phiTriple_unit ℓ w) h₂.nonneg
  refine (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right (h.second hl i w) hm)
      (mul_le_mul_of_nonneg_left he ht))
    (mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_left hx ht)) ht)).trans_eq ?_
  unfold secondCost
  field_simp

end Hubbard.Line.Cubic

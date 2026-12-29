module

public import Hubbard.CubicAverage
public import Hubbard.CubicOrderedSupport

/-!
# Smoothness, support and orthogonality after averaging the widths
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ε d a₀ : ℝ} {K n : ℕ} {σ : TripleOrder} {lead : Bool}

theorem smooth_finset_sum {α : Type*} (s : Finset α) {f : α → Triple → ℝ}
    (h : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
  rw [show (∑ i ∈ s, f i) = (fun x => ∑ i ∈ s, f i x) by ext; simp]
  exact ContDiff.sum fun i _ => h i

theorem avgKernel_smooth (lead : Bool) (σ : TripleOrder) (K : ℕ)
    (hε : 0 < ε) (hd : 0 < d) (a₀ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (avgKernel lead σ K ε d a₀ n) :=
  contDiff_const.smul (smooth_finset_sum (activeWidths K ε d a₀ n)
    (fun j => orderedKernel_smooth lead σ (width_pos K hε hd j) n))

theorem jet_avgKernel (lead : Bool) (σ : TripleOrder) (K : ℕ)
    (hε : 0 < ε) (hd : 0 < d) (a₀ : ℝ) (n : ℕ) (w : List (Fin 3)) (x : Triple) :
    jet w (avgKernel lead σ K ε d a₀ n) x =
      (K : ℝ)⁻¹ * ∑ j ∈ activeWidths K ε d a₀ n,
        jet w (orderedKernel lead σ (width K ε d j) n) x := by
  have h (j : ℕ) := orderedKernel_smooth lead σ (width_pos K hε hd j) n
  rw [avgKernel,jet_smul (smooth_finset_sum _ h),jet_finset_sum _ h,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

theorem avgKernel_support (hε : 0 < ε) (hd : 0 < d)
    {w : List (Fin 3)} {x : Triple} (h : jet w (avgKernel lead σ K ε d a₀ n) x ≠ 0) :
    diameter (x 0) (x 1) (x 2) ≤ 2*(ε*d) ∧
      max (childScale K ε d n) a₀ ≤ minGap (x 0) (x 1) (x 2) := by
  rw [jet_avgKernel lead σ K hε hd] at h
  obtain ⟨j,hj,h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨hj',h₁⟩ := Finset.mem_filter.mp hj
  obtain ⟨h₂,h₃,_⟩ := orderedKernel_support (width_pos K hε hd j) h₀
  have h₄ := width_upper hε.le hd.le (Finset.mem_range.mp hj')
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num)),
    (max_le (childScale_width K hε.le hd.le j n) h₁).trans h₃⟩

theorem avgKernel_disjoint (hε : 0 < ε) (hd : 0 < d)
    {w : List (Fin 3)} {x : Triple} {i j : ℕ} (hij : i < j)
    (hi : jet w (orderedKernel true σ (width K ε d i) n) x ≠ 0)
    (hj : jet w (orderedKernel true σ (width K ε d j) n) x ≠ 0) : False := by
  have h₁ := (orderedKernel_support (width_pos K hε hd i) hi).1
  have h₂ := (orderedKernel_support (width_pos K hε hd j) hj).2.2.2 rfl
  linarith [width_separated K hε.le hd.le hij,width_pos K hε hd i]

end Hubbard.Line.Cubic

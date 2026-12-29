module

public import Hubbard.CubicAverageCost
public import Hubbard.CubicAverageSupport

/-!
# Uniform jet estimates on each shifted lattice

The passage from the pointwise Gevrey bound to the square sum costs
a universal factor 12. It keeps the common child scale in the bound
for every ordered derivative and every active width.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {K n : ℕ} {C d ε a₀ : ℝ}

theorem jet_scale_cost {ℓ D L : ℝ} (lead : Bool) (r n : ℕ)
    (hC : 1 ≤ C) (hℓ : 0 < ℓ) (hL : ℓ ≤ L)
    (hD : 0 < D) (hD' : D ≤ dyadic ℓ n) :
    135 * dyadic ℓ n * ℓ *
      ((if lead then ℓ⁻¹ else 1) * C^(r+1) * (r.factorial:ℝ)^2 * (dyadic ℓ n)⁻¹^r)^2 ≤
      ((12*C)^(r+1) * (r.factorial:ℝ)^2 * D⁻¹^r * weightedRatio 0 ^ n *
        (if lead then 1 else L))^2 := by
  have h₀ : 0 < C := by linarith
  have hs : 0 < dyadic ℓ n := dyadic_pos hℓ n
  have hg : 12 * C^(r+1) ≤ (12*C)^(r+1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have hb : 0 ≤ (if lead then ℓ⁻¹ else (1:ℝ)) := by split <;> positivity
  have hw : 0 ≤ (if lead then (1:ℝ) else ℓ) := by split <;> positivity
  have hr := weightedRatio_pos 0
  have hl : (if lead then (1:ℝ) else ℓ) ≤ (if lead then (1:ℝ) else L) := by
    split <;> simp [hL]
  calc
    _ ≤ 12^2 * dyadic ℓ n * ℓ *
        ((if lead then ℓ⁻¹ else 1) * C^(r+1) * (r.factorial:ℝ)^2 * (dyadic ℓ n)⁻¹^r)^2 := by
      gcongr
      norm_num
    _ = (12 * C^(r+1) * (r.factorial:ℝ)^2 * (dyadic ℓ n)⁻¹^r * weightedRatio 0 ^ n *
        (if lead then 1 else ℓ))^2 := by
      conv_rhs => rw [mul_pow,mul_pow,weightedRatio_zero_sq]
      unfold dyadic
      cases lead <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp
    _ ≤ _ := by
      have he : (dyadic ℓ n)⁻¹ ≤ D⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hD hD'
      gcongr

def KernelJetBound (C : ℝ) : Prop :=
  ∀ (lead : Bool) (σ : TripleOrder) (ℓ : ℝ) (n : ℕ), 0 < ℓ →
    ∀ (w : List (Fin 3)) (x : Triple),
      |jet w (orderedKernel lead σ ℓ n) x| ≤
        (if lead then ℓ⁻¹ else 1) * C^(w.length+1) * (w.length.factorial:ℝ)^2 *
        (dyadic ℓ n)⁻¹ ^ w.length

theorem width_sq_bound (hC : 1 ≤ C) (h : KernelJetBound C)
    (lead : Bool) (σ : TripleOrder) (hε : 0 < ε) (hd : 0 < d) (ha : 1 ≤ a₀)
    (w : List (Fin 3)) (s : Finset (Fin 3 → ℤ)) (hs : ∀ x ∈ s, x 0 = 0)
    (ξ : Triple) {j : ℕ} (hj : j ∈ activeWidths K ε d a₀ n) :
    (∑ x ∈ s, (jet w (orderedKernel lead σ (width K ε d j) n)
      (fun i => (x i:ℝ) + ξ i))^2) ≤
      ((12*C)^(w.length+1) * (w.length.factorial:ℝ)^2 *
        (childScale K ε d n)⁻¹ ^ w.length * weightedRatio 0 ^ n *
        (if lead then 1 else ε*d))^2 := by
  obtain ⟨hj',h₁⟩ := Finset.mem_filter.mp hj
  have hℓ := width_pos K hε hd j
  have h₂ := ha.trans h₁
  have h₃ := h₂.trans (dyadic_le hℓ.le n)
  refine (sum_sq_shifted_triple h₃ h₂ hs ξ (h lead σ _ n hℓ w) ?_).trans
    (jet_scale_cost lead w.length n hC hℓ (width_upper hε.le hd.le (Finset.mem_range.mp hj'))
      (childScale_pos K hε hd n) (childScale_width K hε.le hd.le j n))
  intro x hx
  have h₄ := orderedKernel_support hℓ hx
  exact ⟨h₄.1,h₄.2.2.1⟩

theorem avgKernel_estimate (hC : 1 ≤ C) (h : KernelJetBound C)
    (lead : Bool) (σ : TripleOrder) (K : ℕ) (ε d a₀ : ℝ) (n : ℕ)
    (hK : 0 < K) (hε : 0 < ε) (hd : 0 < d) (ha : 1 ≤ a₀)
    (w : List (Fin 3)) (s : Finset (Fin 3 → ℤ)) (hs : ∀ x ∈ s, x 0 = 0) (ξ : Triple) :
    (∑ x ∈ s, (jet w (avgKernel lead σ K ε d a₀ n) (fun i => (x i:ℝ) + ξ i))^2) ≤
      ((12*C)^(w.length+1) * (w.length.factorial:ℝ)^2 *
        (childScale K ε d n)⁻¹ ^ w.length * weightedRatio 0 ^ n *
        (if lead then (Real.sqrt K)⁻¹ else ε*d))^2 := by
  simp_rw [jet_avgKernel lead σ K hε hd]
  refine sum_sq_average (lead := lead) (s := s) (L := ε*d)
    (B := (12*C)^(w.length+1) * (w.length.factorial:ℝ)^2 *
      (childScale K ε d n)⁻¹ ^ w.length * weightedRatio 0 ^ n) hK (card_activeWidths K ε d a₀ n)
    (fun j x => jet w (orderedKernel lead σ (width K ε d j) n) (fun i => (x i:ℝ) + ξ i))
    (fun _ hj => width_sq_bound hC h lead σ hε hd ha w s hs ξ hj) ?_
  rintro rfl x _ i _ j _ hij
  exact avgKernel_disjoint (K := K) (σ := σ) (n := n) (w := w)
    (x := fun i => (x i:ℝ) + ξ i) hε hd hij

end Hubbard.Line.Cubic

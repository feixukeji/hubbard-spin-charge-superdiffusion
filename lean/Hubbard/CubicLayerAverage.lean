module

public import Hubbard.CubicSortAverage
public import Hubbard.CubicBranch

/-!
# Common layer indexing for all widths

The last active index is defined for each positive threshold and admissible
width. The largest candidate width gives a common outer range. Each inner
sum runs exactly over the active widths at that layer.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {a₀ ℓ ε d D : ℝ} {K m g : ℕ}

def lastIndex (a₀ ℓ : ℝ) : ℕ :=
  if h : 0 < a₀ ∧ a₀ ≤ ℓ then (exists_last_layer h.1 h.2).choose else 0

def retainedScale (a₀ ℓ : ℝ) := dyadic ℓ (lastIndex a₀ ℓ)

theorem lastIndex_iff (ha : 0 < a₀) (hℓ : a₀ ≤ ℓ) (n : ℕ) :
    n ≤ lastIndex a₀ ℓ ↔ a₀ ≤ dyadic ℓ n := by
  rw [lastIndex,dite_eq_left (And.intro ha hℓ)]
  exact (exists_last_layer ha hℓ).choose_spec.1 n

theorem retainedScale_bounds (ha : 0 < a₀) (hℓ : a₀ ≤ ℓ) :
    a₀ ≤ retainedScale a₀ ℓ ∧ retainedScale a₀ ℓ < 2*a₀ := by
  refine ⟨(lastIndex_iff ha hℓ _).mp le_rfl,?_⟩
  rw [retainedScale,lastIndex,dite_eq_left (And.intro ha hℓ)]
  exact (exists_last_layer ha hℓ).choose_spec.2

theorem width_layer_range (ha : 0 < a₀) (hmin : a₀ ≤ fraction K ε*d) (hε : 0 < ε)
    (hd : 0 < d) {j : ℕ} (hj : j < K) :
    Finset.range (lastIndex a₀ (width K ε d j)+1) =
      (Finset.range (lastIndex a₀ (ε*d)+1)).filter
        (fun n => a₀ ≤ dyadic (width K ε d j) n) := by
  have h₁ := hmin.trans (width_lower K hε.le hd.le j)
  have h₂ := width_upper hε.le hd.le hj
  ext n
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.lt_succ_iff,
    Nat.lt_succ_iff,lastIndex_iff ha h₁,lastIndex_iff ha (h₁.trans h₂)]
  exact ⟨fun h => ⟨h.trans (div_le_div_of_nonneg_right h₂ (by positivity)),h⟩,And.right⟩

theorem sum_activeWidths {V : Type*} [AddCommMonoid V]
    (ha : 0 < a₀) (hmin : a₀ ≤ fraction K ε*d) (hε : 0 < ε) (hd : 0 < d)
    (u : ℕ → ℕ → V) :
    (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range (lastIndex a₀ (width K ε d j)+1), u j n) =
    ∑ n ∈ Finset.range (lastIndex a₀ (ε*d)+1), ∑ j ∈ activeWidths K ε d a₀ n, u j n := by
  simp only [activeWidths,Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [width_layer_range ha hmin hε hd (Finset.mem_range.mp hj),Finset.sum_filter]

theorem sum_width_branches {V : Type*} [AddCommMonoid V]
    (ha : 0 < a₀) (hmin : a₀ ≤ fraction K ε*d) (hε : 0 < ε) (hd : 0 < d)
    (u : ℕ → ℕ → TripleOrder → Branch m → V) :
    (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range (lastIndex a₀ (width K ε d j)+1),
      ∑ σ : TripleOrder, ∑ e : Branch m, u j n σ e) =
    ∑ n ∈ Finset.range (lastIndex a₀ (ε*d)+1), ∑ σ : TripleOrder, ∑ e : Branch m,
      ∑ j ∈ activeWidths K ε d a₀ n, u j n σ e := by
  rw [sum_activeWidths ha hmin hε hd]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem physicalWord_layer_average (p : Model) (b : Axis) (a : Fin m → Axis)
    (hg : g ≤ m) (f : Profile m) (D : ℝ) (ha : 0 < a₀)
    (hmin : a₀ ≤ fraction K ε*d) (hε : 0 < ε) (hd : 0 < d) :
    (K:ℂ)⁻¹ • (∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.range (lastIndex a₀ (width K ε d j)+1),
      ∑ σ : TripleOrder, ∑ e : Branch m,
      physicalWord p D (e.weight p σ • rename (childEquiv hg σ e.current)
        (insertTriple (orderedKernel e.lead σ (width K ε d j) n) (e.source f)))
        (e.axes b a e.current) (childAxes (childEquiv hg σ e.current) (e.axes b a))) =
    ∑ n ∈ Finset.range (lastIndex a₀ (ε*d)+1), ∑ σ : TripleOrder, ∑ e : Branch m,
      physicalWord p D (e.weight p σ • childProfile hg σ e.current e.lead K ε d a₀ n (e.source f))
        (e.axes b a e.current) (childAxes (childEquiv hg σ e.current) (e.axes b a)) := by
  rw [sum_width_branches ha hmin hε hd]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => physicalWord_average p (e.axes b a) e.current hg σ
    e.lead K ε d a₀ D (e.weight p σ) n (e.source f)

end Hubbard.Line.Cubic

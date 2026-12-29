module

public import Hubbard.ManyProduct
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute row sums including the translation coordinate

Taking a shared finite set of translations first retains the injectivity
of the entire configuration map. The bound survives the unconditional
limit over that finite set.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line.Many

theorem sum_prod_tsum_inj {ι β : Type*} [Fintype ι] {α : ι → Type*}
    {K : ∀ i, α i → ℝ} {u : ι → ℝ} {s : Finset β} {x : β × ℤ → ∀ i, α i}
    (h0 : ∀ i a, 0 ≤ K i a)
    (h : ∀ i (t : Finset (α i)), ∑ a ∈ t, K i a ≤ u i)
    (hx : Set.InjOn x (↑s ×ˢ Set.univ)) :
    (∀ b ∈ s, Summable (fun z : ℤ => ∏ i, K i (x (b,z) i))) ∧
    (∑ b ∈ s, ∑' z : ℤ, ∏ i, K i (x (b,z) i)) ≤ ∏ i, u i := by
  have hs (b) (hb : b ∈ s) : Summable (fun z : ℤ => ∏ i, K i (x (b,z) i)) := by
    refine summable_of_sum_le (c := ∏ i, u i)
      (fun z => Finset.prod_nonneg fun i _ => h0 _ _) fun t => ?_
    refine sum_prod_inj (x := fun z => x (b,z)) h0 h ?_
    intro y _ z _ e
    exact congrArg Prod.snd (hx (x₁ := (b,y)) (x₂ := (b,z))
      ⟨hb,Set.mem_univ _⟩ ⟨hb,Set.mem_univ _⟩ e)
  refine ⟨hs, ?_⟩
  have ht : Tendsto (fun t : Finset ℤ => ∑ b ∈ s, ∑ z ∈ t, ∏ i, K i (x (b,z) i))
      atTop (𝓝 (∑ b ∈ s, ∑' z : ℤ, ∏ i, K i (x (b,z) i))) :=
    tendsto_finsetSum s (fun b hb => (hs b hb).hasSum)
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  have hsub : (↑(s ×ˢ t) : Set (β × ℤ)) ⊆ ↑s ×ˢ (Set.univ : Set ℤ) := by
    intro y hy
    exact ⟨(Finset.mem_product.mp hy).1, Set.mem_univ _⟩
  have he := sum_prod_inj h0 h (hx.mono hsub)
  rw [Finset.sum_product] at he
  exact he

end Hubbard.Line.Many

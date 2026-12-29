module

public import Hubbard.CubicLayerBranch

/-!
# The retained vector at one fixed relative configuration

The cross products are expanded only where their coefficients are nonzero.
In particular we only move the current past the two new spins after checking
the bond is disjoint from both of them.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m N : ℕ} {ℓ : ℝ}

def branchEntry (p : Model) (ℓ : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) (n : ℕ) (σ : TripleOrder) (e : Branch m) :=
  (e.weight p σ : ℂ) • layerCoeff ℓ n σ e.lead (e.source f) t 0 y z •
    relativeWord p (e.axes b a) e.current 0 y z t

def newEntry (p : Model) (ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) (last : Bool) :=
  scale p • retainedNew u ℓ f last t 0 y z •
    attach p b a none (newProduct last 0 y z) t

def oldEntry (p : Model) (ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) (i : Fin m) :=
  oldScale p • scale p • retain u (oldLeading ℓ f i) t 0 y z •
    attach p b a (some i) (COp 0 y * spinAxis .y z) t

theorem new_entry (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (p : Model) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) (last : Bool) :
    newEntry p ℓ (dyadic ℓ N) f b a y z t last =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ d : Bool, ∑ neg : Bool,
        branchEntry p ℓ f b a y z t n σ (.inl (last,d,neg)) := by
  have he : newEntry p ℓ (dyadic ℓ N) f b a y z t last =
      retainedNew (dyadic ℓ N) ℓ f last t 0 y z •
      ∑ neg : Bool, ((branchCost p * component neg : ℝ):ℂ) •
        newWord p b a last neg 0 y z t := by
    rw [newEntry,smul_comm]
    by_cases h : retainedNew (dyadic ℓ N) ℓ f last t 0 y z = 0
    · rw [h,zero_smul,zero_smul]
    obtain ⟨hy,hy',hz,hz',_⟩ := retain_separated hn h
    rw [new_components p b a last t hy (by simpa using hy') hz (by simpa using hz')]
  rw [he,new_layer_sum hℓ hn]
  simp only [Finset.sum_smul]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun neg _ => ?_
  simp only [branchEntry,Branch.weight,Branch.axes,Branch.current,Branch.source,Branch.lead,
    newWord,smul_smul,Complex.ofReal_mul]
  congr 1
  ring

theorem old_entry (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (p : Model) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) (i : Fin m) :
    oldEntry p ℓ (dyadic ℓ N) f b a y z t i =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ neg : Bool,
        branchEntry p ℓ f b a y z t n σ (.inr (i,neg)) := by
  rw [oldEntry,smul_comm (scale p),smul_comm (oldScale p),old_components p b a i,
    old_layer_sum hℓ hn]
  simp only [Finset.sum_smul]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun neg _ => ?_
  simp only [branchEntry,Branch.weight,Branch.axes,Branch.current,Branch.source,Branch.lead,
    oldWord,smul_smul,Complex.ofReal_mul]
  congr 1
  ring

theorem swap_double {α β γ V : Type*} [AddCommMonoid V]
    (S : Finset α) (T : Finset β) (U : Finset γ) (v : α → β → γ → V) :
    (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ U, v i j k) = ∑ j ∈ T, ∑ k ∈ U, ∑ i ∈ S, v i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem all_entries (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (p : Model) (f : Profile m) (b : Axis) (a : Fin m → Axis)
    (y z : ℤ) (t : OldSites m) :
    (∑ last : Bool, newEntry p ℓ (dyadic ℓ N) f b a y z t last) +
      (∑ i : Fin m, oldEntry p ℓ (dyadic ℓ N) f b a y z t i) =
    ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ e : Branch m,
      branchEntry p ℓ f b a y z t n σ e := by
  simp only [new_entry hℓ hn,old_entry hℓ hn,Branch,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (swap_double _ _ _ _) (swap_double _ _ _ _)

end Hubbard.Line.Cubic

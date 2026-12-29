module

public import Hubbard.CubicBranchEntry
public import Hubbard.CubicSortAverage

/-!
# One width of the retained leading operator

At the end of this file every new current is the physical zero-momentum
word of a real scalar profile. The old and new sites have already been
sorted and the current has been moved to its own transversal.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {m N g : ℕ} {ℓ D d a₀ : ℝ} {f : Profile m}

def configSum {V : Type*} [AddCommMonoid V] (D ℓ : ℝ)
    (u : ℤ → ℤ → OldSites m → V) :=
  ∑ y ∈ window 1 ℓ, ∑ z ∈ window 1 ℓ, ∑ t ∈ box m (D+(2*ℓ+3)), u y z t

theorem configSum_sum {V ι : Type*} [AddCommMonoid V] (D ℓ : ℝ)
    (s : Finset ι) (v : ℤ → ℤ → OldSites m → ι → V) :
    configSum D ℓ (fun y z t => ∑ i ∈ s, v y z t i) =
      ∑ i ∈ s, configSum D ℓ (fun y z t => v y z t i) := by
  unfold configSum
  conv_lhs =>
    arg 2
    ext y
    arg 2
    ext z
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem restored_config (p : Model) (D ℓ u : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :
    restoredLeading p D ℓ u f b a =
      configSum D ℓ (fun y z t =>
        (∑ last : Bool, newEntry p ℓ u f b a y z t last) +
          ∑ i : Fin m, oldEntry p ℓ u f b a y z t i) := by
  have he (v w : ℤ → ℤ → OldSites m → LineHilbert p) :
      configSum D ℓ (fun y z t => v y z t + w y z t) =
        configSum D ℓ v + configSum D ℓ w := by
    simp only [configSum,Finset.sum_add_distrib]
  rw [restoredLeading,he,configSum_sum,configSum_sum,Fintype.sum_bool,add_comm
    (configSum D ℓ (fun y z t => newEntry p ℓ u f b a y z t true))]
  simp only [newEntry,oldEntry,configSum,relSum,retainedNew,newProduct,Bool.false_eq_true,
    ite_false,ite_true,smul_add,Finset.smul_sum]

theorem restored_branches (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (p : Model) (D : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :
    restoredLeading p D ℓ (dyadic ℓ N) f b a =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ e : Branch m,
        (e.weight p σ : ℂ) • relSum D ℓ (layerCoeff ℓ n σ e.lead (e.source f))
          (relativeWord p (e.axes b a) e.current) := by
  rw [restored_config]
  simp only [all_entries hℓ hn,configSum_sum]
  simp only [branchEntry,configSum,relSum,Finset.smul_sum]

theorem branch_support (e : Branch m) (hf : Separated g (max d a₀) f)
    (hs : SpanBound (D-d) f) (hi : Stationary f) (hsmooth : ContDiff ℝ ∞ f) :
    Separated g (max d a₀) (e.source f) ∧ SpanBound (D-d) (e.source f) ∧
      Stationary (e.source f) := by
  have h (i : Option (Fin m)) := And.intro (hf.partialAt i)
    (And.intro (hs.partialAt i) (hi.partialAt hsmooth i))
  rcases e with ⟨_,δ,_⟩|⟨i,_⟩
  · cases δ
    · exact h none
    · exact ⟨hf,hs,hi⟩
  · exact h (some i)

theorem restored_one_width (p : Model) (b : Axis) (a : Fin m → Axis)
    (hg : g ≤ m) (hf : Separated g (max d a₀) f) (hd : 0 < d) (hℓ : 0 < ℓ)
    (hsmall : ℓ ≤ d/100) (ha : 2 ≤ a₀) (hn : a₀ ≤ dyadic ℓ N)
    (hs : SpanBound (D-d) f) (hi : Stationary f) (hsmooth : ContDiff ℝ ∞ f) :
    restoredLeading p D ℓ (dyadic ℓ N) f b a =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ e : Branch m,
        physicalWord p D (e.weight p σ • rename (childEquiv hg σ e.current)
          (insertTriple (orderedKernel e.lead σ ℓ n) (e.source f)))
          (e.axes b a e.current) (childAxes (childEquiv hg σ e.current) (e.axes b a)) := by
  rw [restored_branches hℓ (show 1 ≤ dyadic ℓ N by linarith)]
  refine Finset.sum_congr rfl fun n hn' => Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨hf',hs',hi'⟩ := branch_support e hf hs hi hsmooth
  have hn'' := hn.trans (dyadic_anti hℓ.le (Nat.le_of_lt_succ (Finset.mem_range.mp hn')))
  rw [physicalWord_smul,layerCoeff,relativeWord_ordered p _ _ hg hf' hd hℓ hsmall ha hn'' hs' hi']

end Hubbard.Line.Cubic

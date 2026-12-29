module

public import Hubbard.CubicComponents
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# The six order chambers with the exact signs

Each nonzero layer lies strictly away from every collision. Its value is
therefore assigned to exactly one permutation, the increasing permutation
of its three positions. This also removes the second endpoint of the
current bond in the off-bond indicator.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {v : Triple} {σ : TripleOrder} {ℓ : ℝ} {N n : ℕ}

theorem chamber_strict (h : v (σ 0) < v (σ 1) ∧ v (σ 1) < v (σ 2)) :
    StrictMono (v ∘ σ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact h.1
    | exact h.2
    | exact h.1.trans h.2
    | exact absurd hij (by decide)

theorem chamber_unique (h : v (σ 0) < v (σ 1) ∧ v (σ 1) < v (σ 2)) :
    σ = Tuple.sort v := by
  have hm := chamber_strict h
  have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr hm.monotone
  have hi : Function.Injective v := by
    intro i j hij
    apply σ.symm.injective
    apply hm.injective
    simpa using hij
  exact Equiv.ext fun i => hi (congrFun he i)

theorem sum_chamber (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ n)
    (lead : Bool) (v : Triple) (w : TripleOrder → ℝ) (c : ℂ)
    (hw : ∀ σ : TripleOrder, StrictMono (v ∘ σ) → 1 < minGap (v 0) (v 1) (v 2) →
      (w σ : ℂ) = c) :
    ∑ σ : TripleOrder, (w σ : ℂ) * (orderedKernel lead σ ℓ n v : ℂ) =
      c * (fullKernel lead ℓ n v : ℂ) := by
  by_cases he : fullKernel lead ℓ n v = 0
  · simp [orderedKernel,he]
  have hg := hn.trans_lt (layer_support gevreyCutoff_cutoff hℓ
    (n := n) (x := v 0) (y := v 1) (z := v 2) (right_ne_zero_of_mul he)).1
  have hi : Function.Injective v := by
    intro i j hij
    by_contra h
    have hb := hg.trans_le (minGap_le_pair v i j h)
    rw [hij,sub_self,abs_zero] at hb
    norm_num at hb
  have hs := (Tuple.monotone_sort v).strictMono_of_injective (hi.comp (Tuple.sort v).injective)
  rw [Finset.sum_eq_single_of_mem (Tuple.sort v) (Finset.mem_univ _)]
  · rw [hw _ hs hg,orderedKernel,ite_eq_left]
    exact ⟨hs (show (0:Fin 3) < 1 by decide),hs (show (1:Fin 3) < 2 by decide)⟩
  · intro σ _ hσ
    rw [orderedKernel,ite_eq_right (fun h => hσ (chamber_unique h)),Complex.ofReal_zero,mul_zero]

theorem sum_chambers (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (lead : Bool) (v : Triple) (w : TripleOrder → ℝ) (c : ℂ)
    (hw : ∀ σ : TripleOrder, StrictMono (v ∘ σ) → 1 < minGap (v 0) (v 1) (v 2) →
      (w σ : ℂ) = c) :
    ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder,
      (w σ : ℂ) * (orderedKernel lead σ ℓ n v : ℂ) =
      c * (leadingFactor lead ℓ v : ℂ) *
        (zeta gevreyCutoff (dyadic ℓ N) (v 0) (v 1) (v 2) : ℂ) := by
  have h (n : ℕ) (h' : n ∈ Finset.range (N+1)) :
      (∑ σ : TripleOrder, (w σ : ℂ) * (orderedKernel lead σ ℓ n v : ℂ)) =
        c * (fullKernel lead ℓ n v : ℂ) :=
    sum_chamber hℓ (hn.trans (dyadic_anti hℓ.le (Nat.le_of_lt_succ (Finset.mem_range.mp h'))))
      lead v w c hw
  rw [Finset.sum_congr rfl h]
  simp only [fullKernel,Pi.mul_apply,layerTriple,Complex.ofReal_mul,← Finset.mul_sum,
    ← Complex.ofReal_sum,layer_sum]
  by_cases he : leadingFactor lead ℓ v = 0
  · simp [he]
  have hg := (minGap_le_diameter ..).trans (leadingFactor_support hℓ he).1
  rw [zeta_zero gevreyCutoff_cutoff (by positivity) hg,sub_zero,mul_assoc]

theorem chamber_lt (h : StrictMono (v ∘ σ)) (i j : Fin 3) :
    σ.symm i < σ.symm j ↔ v i < v j := by
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    (h.lt_iff_lt (a := σ.symm i) (b := σ.symm j)).symm

def signedOff (x y : ℤ) : ℂ := if y = x ∨ y = x+1 then 0 else sign x y

def newSign (last : Bool) (x y z : ℤ) : ℂ :=
  if last then (if y < z then 1 else 0) else signedOff x y

theorem chamber_new (last : Bool) (x y z : ℤ)
    (h : StrictMono (positions x y z ∘ σ)) (hg : 1 < minGap x y z) :
    (newWeight last σ : ℂ) = newSign last x y z := by
  have h₁ : σ.symm 0 < σ.symm 1 ↔ x < y := by
    simpa [positions] using chamber_lt h 0 1
  have h₂ : σ.symm 1 < σ.symm 2 ↔ y < z := by
    simpa [positions] using chamber_lt h 1 2
  have he : 1 < |(y:ℝ)-x| := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hy : y ≠ x := by intro hh; subst y; norm_num at he
  have hy' : y ≠ x+1 := by intro hh; subst y; norm_num at he
  cases last
  · by_cases hxy : x < y
    · simp [newWeight,orderSign,h₁,newSign,signedOff,hy,hy',sign,hxy]
    · simp [newWeight,orderSign,h₁,newSign,signedOff,hy,hy',sign,hxy,show y < x by omega]
  · by_cases h' : y < z <;> simp [newWeight,orderLast,h₂,newSign,h']

theorem chamber_old (x y z : ℤ) (h : StrictMono (positions x y z ∘ σ)) :
    (orderOld σ : ℂ) = if x < y then 1 else 0 := by
  have h₁ : σ.symm 0 < σ.symm 1 ↔ x < y := by
    simpa [positions] using chamber_lt h 0 1
  by_cases hxy : x < y <;> simp [orderOld,h₁,hxy]

end Hubbard.Line.Cubic

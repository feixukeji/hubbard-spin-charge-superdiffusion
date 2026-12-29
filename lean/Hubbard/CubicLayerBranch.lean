module

public import Hubbard.CubicOrderSum

/-!
# Exact scalar decomposition of the retained leading coefficients

At a fixed width, all active layers are taken before any norm. The
barycentre is evaluated at the actual integral positions. There is no
rounding of a third-lattice position.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m N : ℕ} {ℓ : ℝ}

theorem relative_insert (h : Triple → ℝ) (f : Profile m) (t : OldSites m) (x y z : ℤ) :
    relativeCoeff (insertTriple h f) t x y z =
      (h (positions x y z) : ℂ) * slice f t (center x y z) := by
  let v := fun i => (packedSites x y z t i:ℝ)
  have he : firstThree v = positions x y z := by
    funext j
    fin_cases j <;> rfl
  have hc : collapse v = row t (center x y z) := by
    funext i
    cases i <;> rfl
  change ((h (firstThree v) * f (collapse v) : ℝ) : ℂ) = _
  rw [he,hc,Complex.ofReal_mul,slice]

def layerCoeff (ℓ : ℝ) (n : ℕ) (σ : TripleOrder) (lead : Bool) (f : Profile m) :=
  relativeCoeff (insertTriple (orderedKernel lead σ ℓ n) f)

theorem layer_coeff_sum (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (lead : Bool) (f : Profile m) (t : OldSites m) (x y z : ℤ)
    (w : TripleOrder → ℝ) (c : ℂ)
    (hw : ∀ σ : TripleOrder, StrictMono (positions x y z ∘ σ) → 1 < minGap x y z →
      (w σ : ℂ) = c) :
    ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder,
      (w σ : ℂ) * layerCoeff ℓ n σ lead f t x y z =
      c * (leadingFactor lead ℓ (positions x y z) : ℂ) *
        (zeta gevreyCutoff (dyadic ℓ N) x y z : ℂ) * slice f t (center x y z) := by
  simp only [layerCoeff,relative_insert,← mul_assoc,← Finset.sum_mul]
  exact congrArg (· * slice f t (center x y z))
    (sum_chambers hℓ hn lead (positions x y z) w c hw)

def retainedNew (u ℓ : ℝ) (f : Profile m) (last : Bool) :=
  retain u (if last then newLast ℓ f else newOff ℓ f)

theorem retainedNew_eq (u ℓ : ℝ) (f : Profile m) (last : Bool)
    (t : OldSites m) (x y z : ℤ) :
    retainedNew u ℓ f last t x y z =
      (zeta gevreyCutoff u x y z : ℂ) * (newSign last x y z * leading ℓ f t x y z) := by
  cases last <;> simp [retainedNew,retain,newLast,newOff,newSign,lastWeight,
    offWeight,signedOff,ite_mul]

theorem new_layer_sum (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (f : Profile m) (last : Bool) (t : OldSites m) (x y z : ℤ) :
    retainedNew (dyadic ℓ N) ℓ f last t x y z =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, ∑ d : Bool,
        ((newWeight last σ * cutoffFactor d:ℝ):ℂ) *
          layerCoeff ℓ n σ d (sourceAt d f) t x y z := by
  have h (d : Bool) : ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder,
      ((newWeight last σ * cutoffFactor d:ℝ):ℂ) *
        layerCoeff ℓ n σ d (sourceAt d f) t x y z =
      ((newSign last x y z * (cutoffFactor d:ℂ)) *
        (leadingFactor d ℓ (positions x y z) : ℂ) *
        (zeta gevreyCutoff (dyadic ℓ N) x y z : ℂ) * slice (sourceAt d f) t (center x y z)) :=
    layer_coeff_sum hℓ hn d (sourceAt d f) t x y z
      (fun σ => newWeight last σ * cutoffFactor d) _ (by
        intro σ hs hg
        rw [Complex.ofReal_mul,chamber_new last x y z hs hg])
  rw [retainedNew_eq,leading_eq]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,h]
  simp only [cutoffFactor,sourceAt,leadingFactor,ite_true,Bool.false_eq_true,ite_false,
    Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem old_layer_sum (hℓ : 0 < ℓ) (hn : 1 ≤ dyadic ℓ N)
    (f : Profile m) (i : Fin m) (t : OldSites m) (x y z : ℤ) :
    retain (dyadic ℓ N) (oldLeading ℓ f i) t x y z =
      ∑ n ∈ Finset.range (N+1), ∑ σ : TripleOrder, (orderOld σ:ℂ) *
        layerCoeff ℓ n σ false (partialAt (some i) f) t x y z := by
  rw [layer_coeff_sum hℓ hn false _ _ _ _ _ orderOld
    (if x < y then 1 else 0) (fun _ h _ => chamber_old x y z h)]
  have he : (leadingFactor false ℓ (positions x y z) : ℂ) *
      slice (partialAt (some i) f) t (center x y z) =
      unpacked gevreyCutoff ℓ (partialAt (some i) f) t x y z := by
    rw [leadingFactor,ite_eq_right (by decide),phiTriple_eq]
    rfl
  rw [retain,oldLeading,ordered,← he]
  split <;> ring

end Hubbard.Line.Cubic

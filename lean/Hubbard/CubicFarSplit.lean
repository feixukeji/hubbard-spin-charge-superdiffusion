module

public import Hubbard.CubicFarRestore
public import Hubbard.CubicLeading
public import Hubbard.CubicQuotient

/-!
# Exact splitting of the derivative into local errors and leading words

Taylor remainders are retained as colon products, including on the
support of the smooth collision cutoff. Only the resulting leading
terms have their pair contractions removed.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m : ℕ}

def tripleTerms (hh : p.h = 0) (D ℓ : ℝ) (b : Axis) (a : Fin m → Axis)
    (G H : OldSites m → Kernel) (I : Fin m → OldSites m → Kernel) :=
  scale p •
    (relSum D ℓ G (fun x y z => attach p b a none (jsTriple hh z x y)) +
     relSum D ℓ H (fun x y z => attach p b a none (lastTriple hh y z x))) +
  ∑ i : Fin m, oldScale p • scale p •
    relSum D ℓ (I i) (fun x y z => attach p b a (some i) (spinTriple hh x y z))

def pairTerms (hh : p.h = 0) (D ℓ : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  scale p • (p.U:ℂ)⁻¹ •
    (relPair D ℓ (fun t => bondStep (unpacked gevreyCutoff ℓ f t))
      (fun x z => attach p b a none (colon₂ (kBlock hh x) (sBlock hh .y z))) +
     relPair D ℓ (fun t => bondLast (unpacked gevreyCutoff ℓ f t))
      (fun x z => attach p b a none (colon₂ (jBlock p .z x) (jBlock p .y z)))) +
  ∑ i : Fin m, oldScale p • scale p • (p.U:ℂ)⁻¹ •
    relPair D ℓ (fun t => F (unpacked gevreyCutoff ℓ (oldStep i f) t))
      (fun x z => attach p b a (some i) (colon₂ (jBlock p .z x) (sBlock hh .y z)))

def rawOff (ℓ : ℝ) (f : Profile m) : OldSites m → Kernel := fun t => off (unpacked gevreyCutoff ℓ f t)
def rawLast (ℓ : ℝ) (f : Profile m) : OldSites m → Kernel :=
  fun t => lastCoeff (unpacked gevreyCutoff ℓ f t)
def rawOld (ℓ : ℝ) (f : Profile m) (i : Fin m) : OldSites m → Kernel :=
  fun t => ordered (unpacked gevreyCutoff ℓ (oldStep i f) t)

def discardedTerms (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  tripleTerms hh D ℓ b a
    (rawOff ℓ f - retain u (rawOff ℓ f))
    (rawLast ℓ f - retain u (rawLast ℓ f))
    (fun i => rawOld ℓ f i - retain u (rawOld ℓ f i))

def taylorError (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  tripleTerms hh D ℓ b a
    (retain u (rawOff ℓ f - newOff ℓ f))
    (retain u (rawLast ℓ f - newLast ℓ f))
    (fun i => retain u (rawOld ℓ f i - oldLeading ℓ f i))

def retainedLeading (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  tripleTerms hh D ℓ b a
    (retain u (newOff ℓ f))
    (retain u (newLast ℓ f))
    (fun i => retain u (oldLeading ℓ f i))

def restoredLeading (p : Model) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  scale p •
    (relSum D ℓ (retain u (newOff ℓ f))
      (fun x y z => attach p b a none (JSOp x y * spinAxis .y z)) +
     relSum D ℓ (retain u (newLast ℓ f))
      (fun x y z => attach p b a none (COp y z * currentAxis .y x))) +
  ∑ i : Fin m, oldScale p • scale p •
    relSum D ℓ (retain u (oldLeading ℓ f i))
      (fun x y z => attach p b a (some i) (COp x y * spinAxis .y z))

def restoreError (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  retainedLeading hh D ℓ u f b a - restoredLeading p D ℓ u f b a

theorem retain_sub (u : ℝ) (G H : OldSites m → Kernel) :
    retain u (G-H) = retain u G - retain u H := by
  funext t x y z
  simp only [retain,Pi.sub_apply,mul_sub]

theorem relSum_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (D ℓ : ℝ) (G H : OldSites m → Kernel) (v : ℤ → ℤ → ℤ → OldSites m → V) :
    relSum D ℓ (G-H) v = relSum D ℓ G v - relSum D ℓ H v := by
  simp only [relSum,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem tripleTerms_sub (hh : p.h = 0) (D ℓ : ℝ) (b : Axis) (a : Fin m → Axis)
    (G H : OldSites m → Kernel) (I : Fin m → OldSites m → Kernel)
    (G' H' : OldSites m → Kernel) (I' : Fin m → OldSites m → Kernel) :
    tripleTerms hh D ℓ b a (G-G') (H-H') (fun i => I i - I' i) =
      tripleTerms hh D ℓ b a G H I - tripleTerms hh D ℓ b a G' H' I' := by
  simp only [tripleTerms,relSum_sub,smul_sub,smul_add,Finset.sum_sub_distrib]
  abel

theorem rawTerms_split (hh : p.h = 0) (D ℓ : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :
    relResidual hh gevreyCutoff D ℓ f b a + relOld hh gevreyCutoff D ℓ f b a =
      tripleTerms hh D ℓ b a (rawOff ℓ f) (rawLast ℓ f) (rawOld ℓ f) +
        pairTerms hh D ℓ f b a := by
  unfold rawOff rawLast rawOld
  simp only [relResidual,relOld,relPrimitive,tripleTerms,pairTerms,
    smul_add,Finset.sum_add_distrib]
  abel

theorem relative_split (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :
    relResidual hh gevreyCutoff D ℓ f b a + relOld hh gevreyCutoff D ℓ f b a =
      discardedTerms hh D ℓ u f b a + taylorError hh D ℓ u f b a +
      restoredLeading p D ℓ u f b a + restoreError hh D ℓ u f b a +
      pairTerms hh D ℓ f b a := by
  rw [rawTerms_split,discardedTerms,taylorError,restoreError,retainedLeading]
  simp only [retain_sub,tripleTerms_sub]
  abel

end Hubbard.Line.Cubic

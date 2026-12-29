module

public import Hubbard.CubicDomain
public import Hubbard.CubicTransport

/-!
# Exact cubic primitive on the infinite Hubbard chain

The coefficient can have arbitrary finite support, including contact
configurations. Every product is an element of the quasi-local algebra.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

variable {p : Model} {s : Finset ℤ} {G : Kernel}

theorem derives_cross (hh : p.h = 0) (i j : ℤ) (h : i < j) :
    Derives p (COp i j) (crossDiff JSOp AOp i j) := by
  refine ⟨(CAt_local i j).mem_alg, ?_⟩
  by_cases hc : i+1 = j
  · subst j
    simpa only [flow_zero,crossDiff,ite_true] using COp_derivative_one p i hh 0
  · simpa only [flow_zero,crossDiff,ite_eq_right hc] using
      COp_derivative_far p i j hh (by omega) 0

def crossSpin (i j k : ℤ) := jordan (COp i j) (spinAxis .y k)
def crossCurrent (i j x : ℤ) := jordan (COp i j) (currentAxis .y x)
def jsSpin (k x y : ℤ) := jordan (JSOp x y) (spinAxis .y k)
def contact (k x : ℤ) := jordan (AOp x) (spinAxis .y k)
def jSpin (x k : ℤ) := jordan (currentAxis .z x) (spinAxis .y k)
def kSpin (k x : ℤ) := jordan (KOp x) (spinAxis .y k)
def jCurrent (x k : ℤ) := jordan (currentAxis .z x) (currentAxis .y k)

theorem derives_crossSpin (hh : p.h = 0) (G : Kernel) (k i j : ℤ) :
    Derives p (ordered G i j k • crossSpin i j k)
      (ordered G i j k • crossDiff (jsSpin k) (contact k) i j +
        ordered G i j k • (crossCurrent i j (k-1)-crossCurrent i j k)) := by
  by_cases h : i < j
  · rw [← smul_add]
    have e := ((derives_cross hh i j h).symm_mul (Derives.spin hh .y k)).smul (ordered G i j k)
    by_cases he : i+1 = j <;>
      simpa only [crossSpin,crossCurrent,jsSpin,contact,crossDiff,he,ite_true,ite_false,
        jordan_add,jordan_sub,jordan_sub_right] using e
  · simpa [ordered,h] using (Derives.zero (p := p))

theorem derives_jSpin (p : Model) (hh : p.h = 0) (G : Kernel) (x k : ℤ) :
    Derives p (F G x k • jSpin x k)
      (F G x k • (kSpin k x - kSpin k (x-1)) -
        (p.U:ℂ) • (F G x k • contact k x) +
        F G x k • (jCurrent x (k-1)-jCurrent x k)) := by
  have h := ((Derives.current (p := p) x).symm_mul (Derives.spin hh .y k)).smul (F G x k)
  rw [smul_comm (p.U:ℂ), ← smul_sub, ← smul_add]
  simpa only [jSpin,kSpin,contact,jCurrent,jordan_sub,jordan_smul,jordan_sub_right] using h

variable (s G)

def triple := ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • crossSpin i j k
def counter (g : ℤ → ℂ) := ∑ x ∈ s, L s G g x • spinAxis .x x
def correction := ∑ k ∈ s, ∑ x ∈ s, F G x k • jSpin x k

def first := ∑ k ∈ s, ∑ x ∈ s, ∑ y ∈ s, off G x y k • jsSpin k x y
def second := ∑ x ∈ s, ∑ i ∈ s, ∑ j ∈ s,
  (if i < j then diff G x i j else 0) • crossCurrent i j x
def counterDiff (g : ℤ → ℂ) := ∑ x ∈ s, (L s G g (x+1)-L s G g x) • currentAxis .x x
def interaction := ∑ k ∈ s, ∑ x ∈ s, F G x k • contact k x

def bondDiff := ∑ k ∈ s, ∑ x ∈ s, (F G x k-F G (x+1) k) • kSpin k x
def lastDiff := ∑ k ∈ s, ∑ x ∈ s, (F G x (k+1)-F G x k) • jCurrent x k

/-- The right side of (cubic) before dividing by 2χ. -/
def raw (p : Model) (g : ℤ → ℂ) :=
  triple s G - counter s G g + (p.U:ℂ)⁻¹ • correction s G

/-- The right side of (cdiff) with the adjacent interaction removed. -/
def newDiff (p : Model) (g : ℤ → ℂ) :=
  first s G + second s G - counterDiff s G g +
    (p.U:ℂ)⁻¹ • (bondDiff s G + lastDiff s G)

variable {s G}

theorem derives_triple (hh : p.h = 0) (hs : Covers s G) (hG : Symmetric G) :
    Derives p (triple s G) (first s G + interaction s G + second s G) := by
  have h := Derives.sum s fun k _ => Derives.sum s fun i _ =>
    Derives.sum s fun j _ => derives_crossSpin hh G k i j
  simp only [Finset.sum_add_distrib, cross_sum hs hG, last_sum hs hG] at h
  exact h

theorem derives_counter (hh : p.h = 0) (hs : Covers s G) (g : ℤ → ℂ) :
    Derives p (counter s G g) (counterDiff s G g) := by
  have h := Derives.sum s fun x _ => (Derives.spin hh .x x).smul (L s G g x)
  rw [difference _ _ (hs.L_support g)] at h
  exact h

theorem derives_correction (hh : p.h = 0) (hs : Covers s G) (hG : Symmetric G) :
    Derives p (correction s G)
      (bondDiff s G - (p.U:ℂ) • interaction s G + lastDiff s G) := by
  have h := Derives.sum s fun k _ => Derives.sum s fun x _ => derives_jSpin p hh G x k
  have hb (k : ℤ) := difference_rev (s := s) (fun x => F G x k) (kSpin k)
    (fun i hi => hs i (i+1) k hi)
  have hl : (∑ k ∈ s, ∑ x ∈ s, F G x k • (jCurrent x (k-1)-jCurrent x k)) = lastDiff s G := by
    unfold lastDiff
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => difference (F G x) (jCurrent x)
      (fun i hi => hs.third hG x (x+1) i hi)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,hb,hl] at h
  exact h

/-- The contact contribution from the differentiated cross product cancels
the on-site Hubbard interaction in the differentiated current. -/
theorem cdiff (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (g : ℤ → ℂ) :
    Derives p (raw s G p g) (newDiff s G p g) := by
  have h := ((derives_triple hh hs hG).sub (derives_counter hh hs g)).add
    ((derives_correction hh hs hG).smul (p.U:ℂ)⁻¹)
  rw [smul_add,smul_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hu)] at h
  unfold raw newDiff
  rw [smul_add]
  convert h using 1
  abel

end Hubbard.Line.Cubic

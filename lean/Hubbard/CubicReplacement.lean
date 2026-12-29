module

public import Hubbard.CubicPrimitive
public import Hubbard.LineBulkDensity
public import Hubbard.LineSusceptibility

/-!
# Cubic replacement with the physical spin covariance

Subtracting the indicated pair from the first differentiated sum leaves
a current with the two positive endpoint coefficients of (cancel).
The normalisation is the infinite-chain susceptibility. All old spins
are normalised by the absolute mass of the actual covariance.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

variable {p : Model} {s : Finset ℤ} {G : Kernel}

def reduced (s : Finset ℤ) (G : Kernel) (g : ℤ → ℂ) :=
  ∑ k ∈ s, ∑ x ∈ s, ∑ y ∈ s,
    off G x y k • (jsSpin k x y - g (k-y) • currentAxis .x x)

def surviving (s : Finset ℤ) (G : Kernel) (g : ℤ → ℂ) :=
  ∑ x ∈ s, pair s G g x • currentAxis .x x

theorem cancel_op (hs : Covers s G) (hG : Symmetric G) (g : ℤ → ℂ) :
    first s G - counterDiff s G g = reduced s G g + surviving s G g := by
  have ep : surviving s G g =
      (∑ k ∈ s, ∑ x ∈ s, ∑ y ∈ s, (off G x y k * g (k-y)) • currentAxis .x x) -
        counterDiff s G g := by
    rw [Finset.sum_comm (f := fun k x =>
      ∑ y ∈ s, (off G x y k * g (k-y)) • currentAxis .x x)]
    unfold surviving counterDiff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [← Finset.sum_smul, ← sub_smul, ← cancel hs hG]
    congr 1
    abel
  rw [ep]
  unfold reduced first
  simp only [smul_sub,smul_smul,Finset.sum_sub_distrib]
  abel

def residual (p : Model) (s : Finset ℤ) (G : Kernel) (g : ℤ → ℂ) :=
  reduced s G g + second s G + (p.U:ℂ)⁻¹ • (bondDiff s G + lastDiff s G)

theorem split_diff (p : Model) (hs : Covers s G) (hG : Symmetric G) (g : ℤ → ℂ) :
    newDiff s G p g = surviving s G g + residual p s G g := by
  unfold newDiff residual
  rw [show first s G + second s G - counterDiff s G g =
      (first s G - counterDiff s G g) + second s G by abel,
    cancel_op hs hG]
  abel

theorem pair_symmetric (s : Finset ℤ) (hG : Symmetric G) (g : ℤ → ℂ) (x : ℤ) :
    pair s G g x = ∑ k ∈ s, F G x k * (g (k-x)+g (k-x-1)) := by
  unfold pair F
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hG.swap (x+1) x k, mul_add]

/-- In the spin channel the weight of an old spin is B_abs^(-1/2). -/
def absMass (p : Model) : ℝ := ∑' r, ‖densityPair p .spin r‖
def oldScale (p : Model) : ℂ := ((Real.sqrt (absMass p) : ℂ))⁻¹
def scale (p : Model) : ℂ := (2 * (susceptibility p .spin : ℂ))⁻¹

theorem summable_cov (p : Model) : Summable (densityPair p .spin) := by
  have hg : Summable (fun x : ℤ => rate p ^ x.natAbs) := by
    simpa only [Nat.sub_zero] using (hasSum_interval_rate p 0).summable
  exact (hg.mul_left 8).of_norm_bounded (densityPair_bound p .spin)

theorem susceptibility_le_absMass (p : Model) : susceptibility p .spin ≤ absMass p := by
  have h : HasSum (fun x => (densityPair p .spin x).re) (susceptibility p .spin) :=
    susceptibility_sum p .spin
  rw [← h.tsum_eq]
  exact h.summable.tsum_le_tsum (fun x => Complex.re_le_norm _) (summable_cov p).norm

theorem absMass_pos (p : Model) : 0 < absMass p :=
  lt_of_lt_of_le (susceptibility_pos p .spin) (susceptibility_le_absMass p)

theorem oldScale_normalized (p : Model) :
    ∑' r, ‖oldScale p‖^2 * ‖densityPair p .spin r‖ = 1 := by
  rw [tsum_mul_left]
  change ‖oldScale p‖^2 * absMass p = 1
  rw [oldScale, norm_inv, Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt (absMass_pos p).le, inv_mul_cancel₀ (absMass_pos p).ne']

theorem normalizer (p : Model) :
    2 * (susceptibility p .spin : ℂ) * scale p = 1 :=
  mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    (susceptibility_pos p .spin).ne'))

def primitive (p : Model) (s : Finset ℤ) (G : Kernel) :=
  scale p • raw s G p (densityPair p .spin)

def recovered (p : Model) (s : Finset ℤ) (G : Kernel) :=
  scale p • surviving s G (densityPair p .spin)

def remainderOp (p : Model) (s : Finset ℤ) (G : Kernel) :=
  scale p • residual p s G (densityPair p .spin)

/-- Equation (cubic), with the infinite-chain value of χ. -/
theorem cubic (p : Model) (s : Finset ℤ) (G : Kernel) :
    (2 * (susceptibility p .spin : ℂ)) • primitive p s G = raw s G p (densityPair p .spin) := by
  rw [primitive,smul_smul,normalizer,one_smul]

/-- The derivative after the pair cancellation, before multiplying by old spins. -/
theorem replacement (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) :
    Derives p (primitive p s G) (recovered p s G + remainderOp p s G) := by
  have h := (cdiff hh hu hs hG (densityPair p .spin)).smul (scale p)
  rw [split_diff p hs hG,smul_add] at h
  exact h

def withOld (p : Model) (s : Finset ℤ) (G : Kernel) (w : Word) :=
  primitive p s G * old (oldScale p) w

def withOldDiff (p : Model) (s : Finset ℤ) (G : Kernel) (w : Word) :=
  (recovered p s G + remainderOp p s G) * old (oldScale p) w +
    primitive p s G * oldDiff (oldScale p) w

theorem replacement_old (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (w : Word) :
    Derives p (withOld p s G w) (withOldDiff p s G w) :=
  (replacement hh hu hs hG).mul (derives_old hh _ w)

/-- Arbitrary finite sums over old configurations. Each kernel is allowed
its own support window. -/
theorem replacement_sum {ι : Type*} (hh : p.h = 0) (hu : p.U ≠ 0)
    (t : Finset ι) (s : ι → Finset ℤ) (G : ι → Kernel) (w : ι → Word)
    (hs : ∀ i ∈ t, Covers (s i) (G i)) (hG : ∀ i ∈ t, Symmetric (G i)) :
    Derives p (∑ i ∈ t, withOld p (s i) (G i) (w i))
      (∑ i ∈ t, withOldDiff p (s i) (G i) (w i)) :=
  Derives.sum t fun i hi => replacement_old hh hu (hs i hi) (hG i hi) _

/-- Both witnesses in this statement are membership proofs in the domain
of the actual thermal momentum seminorm. -/
theorem replacement_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (w : Word) :
    (yangianFlow p).Generates
      (vector p 0 (replacement_old hh hu hs hG w).in_span)
      (vector p 0 (replacement_old hh hu hs hG w).derivative_span) :=
  (replacement_old hh hu hs hG w).generates

end Hubbard.Line.Cubic

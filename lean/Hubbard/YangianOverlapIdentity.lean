module

public import Hubbard.YangianProbeTail
public import Hubbard.YangianProbeSum
public import Hubbard.LineYangianLimit
public import Hubbard.EdgeLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Identification of the infinite-chain overlap with the boundary response

The current-current and current-spin-spin terms are both covered by
the uniform finite-chain estimates. Take the limit first at each fixed
pair separation, then over the separations. Uniqueness of the limit
of the same finite Fock trace identifies the coefficient of the
infinite-volume test vector.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line

variable (p : Model)

theorem probeAverage_row_limit (i : ℕ) :
    Tendsto (fun L => ∑' z : ℤ, probeAverage p L i z) atTop (𝓝 (∑' z, probeLimit p i z)) := by
  exact tendsto_tsum_of_dominated_convergence (f := fun L => probeAverage p L i)
    (g := probeLimit p i)
    (((hasSum_bandRate p).summable.mul_left (bandRate p ^ i)).mul_right (8 / rate p))
    (probeAverage_limit p i) (Eventually.of_forall fun L => probeAverage_tail p L i)

theorem probeLimit_zero :
    (∑' z : ℤ, probeLimit p 0 z) = inner ℂ (lineCurrent p .spin 0) (lineCurrent p .spin 0) := by
  rw [lineCurrent_at_zero, inner_vector]
  simp only [momentumPair, phase_zero_left, one_mul, probeLimit, lineProbe, currentOp]

theorem probeLimit_succ (i : ℕ) :
    (∑' z : ℤ, probeLimit p (i+1) z) = yangianCoeff p i := by
  rw [yangianCoeff, lineCurrent_at_zero,yangianC,inner_vector]
  simp only [momentumPair, phase_zero_left, one_mul, probeLimit, lineProbe, zero_add, currentOp]

theorem probeAverage_bilocal_limit :
    Tendsto (fun L => ∑' i : ℕ, ∑' z : ℤ, probeAverage p L (i+1) z)
      atTop (𝓝 (∑' i, yangianCoeff p i)) := by
  have hs := summable_geometric_of_lt_one (bandRate_pos p).le (bandRate_lt_one p)
  have ht := (summable_nat_add_iff 1).mpr hs
  exact tendsto_tsum_of_dominated_convergence
    (f := fun L i => ∑' z : ℤ, probeAverage p L (i+1) z) (g := yangianCoeff p)
    ((ht.mul_right (bandMass p)).mul_right (8 / rate p))
    (fun i => by rw [← probeLimit_succ]; exact probeAverage_row_limit p (i+1))
    (Eventually.of_forall fun L i => probeAverage_row_bound p L (i+1))

/-- The thermodynamic limit of the uncut open chain is the ordinary
overlap obtained from the smooth infinite-chain cutoff. -/
theorem edgeOverlap_to_cutY :
    Tendsto (edgeOverlap p) atTop (𝓝 (cutY_overlap p)) := by
  have h := probeAverage_row_limit p 0
  rw [probeLimit_zero] at h
  refine (((probeAverage_bilocal_limit p).add (h.const_mul (1/(p.U:ℂ)))).comp
    (tendsto_add_atTop_nat 1)).congr ?_
  exact fun L => (edgeOverlap_sum p L).symm

theorem cutY_overlap_eq (hh : p.h = 0) (hu : p.U ≠ 0) :
    cutY_overlap p = (ordinaryEdge p : ℂ) :=
  tendsto_nhds_unique (edgeOverlap_to_cutY p) (ordinaryEdge_limit p hh hu)

/-- The identity in (key) for the actual zero-momentum ordinary Gibbs product. -/
theorem cutY_overlap_halfResponse (hh : p.h = 0) (hu : p.U ≠ 0) :
    cutY_overlap p = (2/(p.U:ℂ)) * halfResponse p :=
  (cutY_overlap_eq p hh hu).trans (ordinaryEdge_eq p hh)

theorem cutY_overlap_real (hh : p.h = 0) (hu : p.U ≠ 0) :
    (cutY_overlap p).im = 0 := by rw [cutY_overlap_eq p hh hu,Complex.ofReal_im]

theorem cutY_overlap_sign (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    0 < p.U * (cutY_overlap p).re := by
  rw [cutY_overlap_eq p hh hu,Complex.ofReal_re]
  exact ordinaryEdge_sign p hβ hh hu

theorem cutY_overlap_ne_zero (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    cutY_overlap p ≠ 0 := by
  rw [cutY_overlap_eq p hh hu]
  exact Complex.ofReal_ne_zero.mpr (ordinaryEdge_ne_zero p hβ hh hu)

theorem cutY_overlap_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    Real.exp (-2*p.β) / (2 * |p.U| * (1 + Real.exp (-p.β*p.U/2) * Real.cosh (p.β*p.μ)))
      ≤ |(cutY_overlap p).re| := by
  rw [cutY_overlap_eq p hh hu,Complex.ofReal_re]
  exact ordinaryEdge_lower p hβ hh hu

theorem cutY_ordinary_limit (hh : p.h = 0) (hu : p.U ≠ 0) :
    Tendsto (fun R => inner ℂ (lineCurrent p .spin 0) (cutY p R))
      atTop (𝓝 (ordinaryEdge p : ℂ)) := by
  rw [← cutY_overlap_eq p hh hu]
  exact tendsto_cutY_overlap p

theorem cutY_symmetrised_limit (hh : p.h = 0) (hu : p.U ≠ 0) :
    Tendsto (fun R => inner ℝ (lineCurrent p .spin 0) (cutY p R)) atTop (𝓝 (ordinaryEdge p)) := by
  simpa only [Function.comp_def, Complex.ofReal_re, real_inner_eq_re_inner ℂ] using!
    (Complex.continuous_re.tendsto _).comp (cutY_ordinary_limit p hh hu)

end Hubbard.Line

module

public import Hubbard.EdgePositive
public import Hubbard.YangianEdgeLimit

/-!
# Strictly positive half-line response and nonzero ordinary overlap

The exact bound survives the half-line limit. The ordinary product is
real at each length by the finite-edge identity and commutation of the
longitudinal spins, so the sign of the limiting overlap is the sign of U.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line
open Fock Yangian Thermal Edge

variable (p : Model)

theorem edgeResponse_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (L : ℕ) :
    edgeLower p ≤ (edgeResponse p L).re :=
  open_edge_lower p hβ hh (L+1)

theorem halfResponse_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) :
    edgeLower p ≤ (halfResponse p).re :=
  ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (edgeResponse_limit p hh)) (Eventually.of_forall (edgeResponse_lower p hβ hh))

theorem halfResponse_pos (hβ : 0 ≤ p.β) (hh : p.h = 0) :
    0 < (halfResponse p).re :=
  (edgeLower_pos p).trans_le (halfResponse_lower p hβ hh)

theorem halfResponse_ne_zero (hβ : 0 ≤ p.β) (hh : p.h = 0) :
    halfResponse p ≠ 0 := by
  intro he
  have h := halfResponse_pos p hβ hh
  rw [he, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem edgePair_real (L i : ℕ) : (edgePair p L i).im = 0 := by
  unfold edgePair
  split
  · rename_i hi
    let k : Fin (L+1) := ⟨i,hi⟩
    let K := Chain.H (L+1) p.U p.μ p.h
    let X := spinZ annihilator 0 * spinZ annihilator k
    have hs (i : Fin (L+1)) : star (spinZ annihilator i) = spinZ annihilator i := by
      simp [spinZ, num, hop, star_smul]
    have hx : star X = X := by
      rw [show X = spinZ annihilator 0 * spinZ annihilator k from rfl,
        star_mul, hs, hs, (spinZ_commute k 0).eq]
    have hk : star K = K := Chain.hamiltonian_selfAdjoint _ _ _ _
    have hw := boltzmann_selfAdjoint hk p.β
    apply Complex.conj_eq_iff_im.mp
    change star ((boltzmann p.β K * X).trace / (boltzmann p.β K).trace) = _
    rw [star_div₀, ← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      star_mul, hx, hw, Matrix.trace_mul_comm]
    rfl
  · rfl

theorem edgeResponse_real (L : ℕ) : (edgeResponse p L).im = 0 := by
  rw [edgeResponse_eq, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ => edgePair_real p L i

theorem halfResponse_real (hh : p.h = 0) : (halfResponse p).im = 0 :=
  tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (edgeResponse_limit p hh))
    (tendsto_const_nhds.congr fun i => (edgeResponse_real p i).symm)

theorem edgeOverlap_real (hh : p.h = 0) (hu : p.U ≠ 0) (L : ℕ) :
    (edgeOverlap p L).im = 0 := by
  have hc : (edgeCorrection p L).im = 0 := by
    simp [edgeCorrection, Complex.im_sum, Complex.mul_im, edgePair_real]
  rw [edgeOverlap_formula p hh hu]
  simp [Complex.mul_im, Complex.div_im, edgeResponse_real, hc]

/-- The ordinary thermodynamic overlap per site on the open chain. -/
def ordinaryEdge : ℝ := 2 / p.U * (halfResponse p).re

theorem ordinaryEdge_eq (hh : p.h = 0) :
    (ordinaryEdge p : ℂ) = (2 / (p.U : ℂ)) * halfResponse p := by
  have he : ((halfResponse p).re : ℂ) = halfResponse p := by
    apply Complex.ext <;> simp [halfResponse_real p hh]
  rw [ordinaryEdge, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, he]

theorem ordinaryEdge_limit (hh : p.h = 0) (hu : p.U ≠ 0) :
    Tendsto (edgeOverlap p) atTop (𝓝 (ordinaryEdge p : ℂ)) := by
  rw [ordinaryEdge_eq p hh]
  exact edgeOverlap_limit p hh hu

theorem ordinaryEdge_sign (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    0 < p.U * ordinaryEdge p := by
  rw [ordinaryEdge, ← mul_assoc, mul_div_cancel₀ _ hu]
  exact mul_pos (by norm_num) (halfResponse_pos p hβ hh)

theorem ordinaryEdge_ne_zero (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    ordinaryEdge p ≠ 0 :=
  right_ne_zero_of_mul (ordinaryEdge_sign p hβ hh hu).ne'

/-- The explicit quantitative lower bound of Section 3. -/
theorem ordinaryEdge_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    Real.exp (-2*p.β) / (2 * |p.U| * (1 + Real.exp (-p.β*p.U/2) * Real.cosh (p.β*p.μ)))
      ≤ |ordinaryEdge p| := by
  rw [ordinaryEdge, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (halfResponse_pos p hβ hh)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (halfResponse_lower p hβ hh)
    (div_nonneg (by norm_num) (abs_nonneg _)))
  have hc : 0 < 1 + Real.exp (-p.β*p.U/2) * Real.cosh (p.β*p.μ) :=
    add_pos one_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _))
  have hu' := abs_pos.mpr hu
  unfold edgeLower singleProbability
  exact le_of_eq (by field_simp; ring)

end Hubbard.Line


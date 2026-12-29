module

public import Hubbard.LineRealTruncation
public import Hubbard.ChainEmbedding
public import Hubbard.LineLocalClustering

/-!
# Real-time locality on the infinite Hubbard chain

The finite segment Hamiltonian is embedded in the completed CAR algebra.
Its inner dynamics stays in that exact interval. The finite-box factorial
estimate passes to the infinite dynamics by norm convergence.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open CARTrace Thermal

theorem boxEmbed_mem_alg {n : ℕ} {S : Set ℤ} {X : Mat n} (hx : X ∈ supp n S) :
    boxEmbed n X ∈ alg annihilate S := by
  unfold supp alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    rw [boxEmbed_annihilator]
    exact CARTrace.gen_mem (c := annihilate) (S := S) (i := pos i) hi s
  | algebraMap r => rw [AlgHomClass.commutes]; exact (alg annihilate S).algebraMap_mem r
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem boxEmbed_exp (n : ℕ) (X : Mat n) : boxEmbed n (exp X) = exp (boxEmbed n X) := by
  let _ : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ ChainAlg := .restrictScalars ℚ ℂ _
  exact map_exp (boxEmbed n) (boxEmbed_isometry n).continuous X

namespace LR

variable (p : Model) {a b : ℤ} {A : ChainAlg}

theorem segment_local (a b : ℤ) : Local (fun n => segment p n a b) := by
  let R := a.natAbs + b.natAbs
  have hs : Set.Icc a b ⊆ (box R : Set ℤ) := by
    intro i hi
    rw [Set.mem_Icc] at hi
    rw [Finset.mem_coe, mem_box]
    unfold R
    omega
  refine ⟨R, fun n _ => supp_mono hs (segment_mem p), ?_⟩
  intro n hn m hm
  apply Matches.sub
  · apply Matches.sum
    intro i hi
    have he : i ∈ box n := box_mono hn (hs (Finset.mem_Icc.mp hi))
    rw [field, field, ite_eq_left he, ite_eq_left (box_mono hm he)]
    exact same_onsite hm he _ _ _
  · apply Matches.sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    have he : i ∈ box n := box_mono hn (hs ⟨hi.1, hi.2.le⟩)
    have he' : i+1 ∈ box n := box_mono hn (hs (by rw [Set.mem_Icc]; omega))
    rw [link, link, ite_eq_left ⟨he,he'⟩, ite_eq_left ⟨box_mono hm he, box_mono hm he'⟩]
    exact same_bond hm he he'

/-- The finite open Hamiltonian as an element of the infinite chain. -/
def segmentH (a b : ℤ) : ChainAlg := ofQuasi (segment_local p a b).quasi

theorem segmentH_mem (a b : ℤ) : segmentH p a b ∈ alg annihilate (Set.Icc a b) := by
  obtain ⟨n, hn⟩ := (segment_local p a b).boxEmbed_eventually.exists
  rw [segmentH, ← hn]
  exact boxEmbed_mem_alg (segment_mem p)

theorem segmentH_self (a b : ℤ) : star (segmentH p a b) = segmentH p a b := by
  obtain ⟨n, hn⟩ := (segment_local p a b).boxEmbed_eventually.exists
  rw [segmentH, ← hn, ← map_star, segment_self]

/-- The internal evolution on an arbitrary finite interval. -/
def internal (a b : ℤ) (t : ℝ) (A : ChainAlg) : ChainAlg :=
  exp ((Complex.I * (t : ℂ)) • segmentH p a b) * A *
    exp ((-Complex.I * (t : ℂ)) • segmentH p a b)

theorem boxEmbed_internal {X : Family} (hx : Local X) (a b : ℤ) (t : ℝ) :
    ∀ᶠ n in atTop, boxEmbed n (evolve t (segment p n a b) (X n)) =
      internal p a b t (ofQuasi hx.quasi) := by
  filter_upwards [(segment_local p a b).boxEmbed_eventually, hx.boxEmbed_eventually] with n hn he
  rw [evolve, map_mul, map_mul, boxEmbed_exp, boxEmbed_exp, map_smul, map_smul, he, hn]
  rfl

theorem internal_mem (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    internal p a b t A ∈ alg annihilate (Set.Icc a b) := by
  obtain ⟨X, hx, rfl, hm⟩ := exists_supported_local ha
  obtain ⟨n, h, hn⟩ := (hm.and (boxEmbed_internal p hx a b t)).exists
  rw [← hn]
  exact boxEmbed_mem_alg (segment_evolve_mem p h t)

theorem norm_internal (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    ‖internal p a b t A‖ = ‖A‖ := by
  obtain ⟨X, hx, rfl, _⟩ := exists_supported_local ha
  obtain ⟨n, h, hn⟩ := (hx.boxEmbed_eventually.and (boxEmbed_internal p hx a b t)).exists
  rw [← hn, norm_boxEmbed, norm_evolve_eq _ _ (segment_self p _ _ _), ← h, norm_boxEmbed]

/-- The full factorial tail. The support and time may be arbitrarily large. -/
theorem flow_truncation (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    ‖flow p t A - internal p (a-r) (b+r) t A‖ ≤
      ‖A‖ * ((8 * |t|) ^ (r+1) / (r+1).factorial) := by
  obtain ⟨X, hx, rfl, hm⟩ := exists_supported_local ha
  rw [flow_ofQuasi]
  refine le_of_tendsto (((hx.quasi.act_real p t).tendsto_boxEmbed.sub
    (tendsto_const_nhds (x := internal p (a-r) (b+r) t (ofQuasi hx.quasi)))).norm) ?_
  filter_upwards [hm, hx.boxEmbed_eventually, boxEmbed_internal p hx (a-r) (b+r) t]
    with n hn he h
  rw [← h, ← map_sub, norm_boxEmbed, ← he, norm_boxEmbed, act, conj_evolve]
  exact box_truncation p hab hn r t

/-- Equation (lr), with unit prefactor and an additional site in the exponent. -/
theorem lieb_robinson (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    ‖flow p t A - internal p (a-r) (b+r) t A‖ ≤
      ‖A‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) := by
  refine (flow_truncation p hab ha r t).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [Nat.cast_succ] using factorial_bound_exp 8 (by norm_num) t (r+1)

end LR

end Hubbard.Line

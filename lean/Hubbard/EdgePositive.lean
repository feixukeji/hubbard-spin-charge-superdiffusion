module

public import Hubbard.EdgeCut
public import Hubbard.LineSegment

/-!
# Endpoint lower bound for the physical open Hubbard chain

For every nonempty chain the argument uses its actual Gibbs state. No
crossing-sign assumption, loop representation or positivity hypothesis
on the endpoint observable is required.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Hubbard.Edge
open Thermal CARTrace Fock

variable {L : ℕ} (U μ β : ℝ)

abbrev Match (X Y : Chain.Space L) := Matches annihilator c Set.univ X Y

theorem match_hop (i j : Fin L) (σ : Spin) :
    Match (hop annihilator i j σ) (hop c i j σ) :=
  (Matches.gen (Set.mem_univ i) σ).star.mul (Matches.gen (Set.mem_univ j) σ)

theorem match_bond (i j : Fin L) :
    Match (bond annihilator i j) (bond c i j) :=
  ((match_hop i j .up).add (match_hop i j .down)).add
    ((match_hop j i .up).add (match_hop j i .down))

theorem match_spin (i : Fin L) : Match (spinZ annihilator i) (spinZ c i) :=
  ((match_hop i i .up).sub (match_hop i i .down)).smul _

theorem match_hamiltonian (B : Bonds L) :
    Match (hamiltonian annihilator Finset.univ B U μ 0) (hamiltonian c Finset.univ B U μ 0) := by
  unfold hamiltonian
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum (fun i _ => match_spin i)) _)
  · exact fun e _ => match_bond e.1 e.2
  · intro i _
    have hh (σ : Spin) := (match_hop i i σ).sub (Matches.one.smul (1/2))
    exact (hh .up).mul (hh .down)
  · exact fun i _ => (((match_hop i i .up).add (match_hop i i .down)).sub Matches.one).smul _

theorem cut_norm (L : ℕ) :
    ‖hamiltonian c Finset.univ (Chain.openBonds L) U μ 0 -
      hamiltonian c Finset.univ (cutBonds L) U μ 0‖ ≤ 2 := by
  let D := Chain.openBonds L \ cutBonds L
  have hc : D.card ≤ 1 := by
    have he (e : Fin L × Fin L) (h : e ∈ D) : e.1.val = 0 ∧ e.2.val = 1 := by
      obtain ⟨ho,hd⟩ := Finset.mem_sdiff.mp h
      have hn := (Finset.mem_filter.mp ho).2
      have hz : e.1.val = 0 := by
        by_contra h'
        exact hd (Finset.mem_filter.mpr ⟨ho,h'⟩)
      exact ⟨hz, by omega⟩
    refine Finset.card_le_one.mpr fun e he' f hf' => ?_
    obtain ⟨h₁,h₂⟩ := he e he'
    obtain ⟨h₃,h₄⟩ := he f hf'
    exact Prod.ext (Fin.ext (h₁.trans h₃.symm)) (Fin.ext (h₂.trans h₄.symm))
  have hh : hamiltonian c Finset.univ (Chain.openBonds L) U μ 0 -
      hamiltonian c Finset.univ (cutBonds L) U μ 0 = -∑ e ∈ D, bond c e.1 e.2 := by
    have hs := Finset.sum_sdiff (f := fun e : Fin L × Fin L => bond c e.1 e.2) (cutBonds_sub L)
    unfold hamiltonian D
    rw [← hs]; abel
  rw [hh, norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2:ℝ)) ?_).trans ?_)
  · intro e he
    have hn := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    rw [← (match_bond e.1 e.2).norm_eq (car_chain L) (car L)]
    apply Line.norm_bond_le_two
    intro h
    rw [h] at hn
    omega
  · rw [Finset.sum_const, nsmul_eq_mul]
    have : (D.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

theorem cut_partition (hβ : 0 ≤ β) (L : ℕ) :
    Real.exp (-2*β) * (partition β (hamiltonian c Finset.univ (Chain.openBonds L) U μ 0)).re ≤
      (partition β (hamiltonian c Finset.univ (cutBonds L) U μ 0)).re := by
  rw [show -2*β = -(β*2) by ring]
  exact partition_perturbation hβ ((car L).hamiltonian_selfAdjoint _ _ _ _ _)
    ((car L).hamiltonian_selfAdjoint _ _ _ _ _) (cut_norm U μ L)

theorem endpoint_bound (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    singleProbability U μ β * Real.exp (-2*β) / 4 ≤
      (gibbs β (Chain.H L U μ 0) (spinZ annihilator 0 * Line.openDensity .spin L)).re := by
  let H := hamiltonian c Finset.univ (Chain.openBonds L) U μ 0
  let K := hamiltonian c Finset.univ (cutBonds L) U μ 0
  let X : Chain.Space L := spinZ c 0 * ∑ i : Fin L, spinZ c i
  have hx : Match (spinZ annihilator 0 * Line.openDensity .spin L) X :=
    (match_spin _).mul (Matches.sum fun i _ => match_spin i)
  rw [Chain.H, (match_hamiltonian U μ (Chain.openBonds L)).gibbs_eq hx (car_chain L) (car L)]
  have hH : star H = H := (car L).hamiltonian_selfAdjoint _ _ _ _ _
  have hK : star K = K := (car L).hamiltonian_selfAdjoint _ _ _ _ _
  have ht := gibbs_numerator_mono U μ β (Chain.openBonds L) hβ (by exact le_rfl) (cutBonds_sub L)
  rw [insertEnd_eq, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul] at ht
  have ht' : (boltzmann β K * X).trace.re ≤ (boltzmann β H * X).trace.re :=
    le_of_mul_le_mul_left ht (by norm_num)
  have hm : (boltzmann β K * X).trace.re =
      singleProbability U μ β / 4 * (partition β K).re := by
    have hc : (boltzmann β K * X).trace =
        (singleProbability U μ β / 4 : ℂ) * partition β K := cut_numerator U μ β L
    rw [hc, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  have he : (gibbs β H X).re * (partition β H).re = (boltzmann β H * X).trace.re := by
    have h := congrArg Complex.re (div_mul_cancel₀ (boltzmann β H * X).trace
      (partition_ne_zero hH β))
    simpa [gibbs, Complex.mul_re, partition_real hH β] using h
  rw [hm] at ht'
  apply (le_of_mul_le_mul_right _ (partition_re_pos hH β))
  rw [he]
  refine le_trans ?_ ht'
  have hz := mul_le_mul_of_nonneg_left (cut_partition U μ β hβ L)
    (div_nonneg (singleProbability_pos U μ β).le (by norm_num : (0:ℝ) ≤ 4))
  exact (le_of_eq (by ring)).trans hz

end Hubbard.Edge

namespace Hubbard.Line

open Edge Fock

def edgeLower (p : Model) := singleProbability p.U p.μ p.β * Real.exp (-2*p.β) / 4

theorem edgeLower_pos (p : Model) : 0 < edgeLower p :=
  div_pos (mul_pos (singleProbability_pos _ _ _) (Real.exp_pos _)) (by norm_num)

/-- Equation (edgepos), including the one-site chain and the zero-temperature-parameter limit. -/
theorem open_edge_lower (p : Model) (hβ : 0 ≤ p.β) (hh : p.h = 0) (L : ℕ) [NeZero L] :
    edgeLower p ≤ (openExpect p (density annihilator .spin 0 * openDensity .spin L)).re := by
  rw [openExpect, hh]
  exact endpoint_bound p.U p.μ p.β hβ L

end Hubbard.Line


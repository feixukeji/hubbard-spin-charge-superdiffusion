module

public import Hubbard.EdgeSite
public import Hubbard.EvenCAR

/-!
# Isolating the first site

The CAR trace comparison transfers the four-state computation to any
representation. Disjoint support then factors the trace against the
remaining interacting chain.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Edge
open Thermal CARTrace

variable {L : ℕ} (U μ β : ℝ)

theorem isolated_moments (i : Fin L) :
    tau (boltzmann β (siteH U μ i) * spinZ c i) = 0 ∧
    tau (boltzmann β (siteH U μ i) * (spinZ c i * spinZ c i)) =
      (singleProbability U μ β / 4 : ℂ) * tau (boltzmann β (siteH U μ i)) := by
  let e : Fin 1 ↪ Fin L := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let d := fun j => c (e j)
  have hd : CAR d := (car L).reindex e
  have hm (σ : Spin) : Matches c d Set.univ (num c 0 σ) (num c i σ) :=
    (Matches.gen (Set.mem_univ 0) σ).star.mul (Matches.gen (Set.mem_univ 0) σ)
  have hs : Matches c d Set.univ (spinZ c 0) (spinZ c i) :=
    ((hm .up).sub (hm .down)).smul _
  have hh : Matches c d Set.univ (siteH U μ 0) (siteH U μ i) :=
    ((((hm .up).sub (Matches.one.smul (1/2))).mul
      ((hm .down).sub (Matches.one.smul (1/2)))).smul _).sub
        ((((hm .up).add (hm .down)).sub Matches.one).smul _ |>.smul _)
  have hw : Matches c d Set.univ (boltzmann β (siteH U μ 0)) (boltzmann β (siteH U μ i)) :=
    (hh.smul _).exp
  rw [← (hw.mul hs).tau_eq (car 1) hd, ← (hw.mul (hs.mul hs)).tau_eq (car 1) hd,
    ← hw.tau_eq (car 1) hd]
  simp only [tau, site_first_moment, site_second_moment, zero_div, partition, mul_div_assoc, and_self]

theorem siteH_even {S : Set (Fin L)} {i : Fin L} (hi : i ∈ S) :
    siteH U μ i ∈ evenAlg c S := by
  have hm (σ : Spin) := sub_mem (hop_even (c := c) hi hi σ)
    ((evenAlg c S).smul_mem (one_mem _) (1/2 : ℂ))
  exact sub_mem ((evenAlg c S).smul_mem (mul_mem (hm .up) (hm .down)) _)
    ((evenAlg c S).smul_mem (density_even hi .charge) _)

def cutBonds (L : ℕ) : Bonds L := (Chain.openBonds L).filter fun e => e.1.val ≠ 0

theorem cutBonds_sub (L : ℕ) : cutBonds L ⊆ Chain.openBonds L := Finset.filter_subset _ _

variable [NeZero L]

def restH (L : ℕ) [NeZero L] : Chain.Space L :=
  (∑ i ∈ Finset.univ.erase (0 : Fin L), siteH U μ i) -
    ∑ e ∈ cutBonds L, bond c e.1 e.2

def restM (L : ℕ) [NeZero L] : Chain.Space L :=
  ∑ i ∈ Finset.univ.erase (0 : Fin L), spinZ c i

theorem cut_eq (L : ℕ) [NeZero L] :
    hamiltonian c Finset.univ (cutBonds L) U μ 0 = siteH U μ 0 + restH U μ L := by
  rw [restH, ← add_sub_assoc, Finset.add_sum_erase _ (siteH U μ) (Finset.mem_univ (0 : Fin L))]
  simp only [siteH, Finset.sum_sub_distrib, ← Finset.smul_sum, hamiltonian,
    Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  abel

theorem restH_mem (L : ℕ) [NeZero L] :
    restH U μ L ∈ alg c {i | i ≠ (0 : Fin L)} := by
  apply evenAlg_le
  apply sub_mem
  · exact sum_mem fun _ hi => siteH_even U μ (Finset.mem_erase.mp hi).1
  · refine sum_mem fun e he => ?_
    have ha := (Finset.mem_filter.mp he).2
    have hb := (Finset.mem_filter.mp (cutBonds_sub L he)).2
    have hx : e.1 ∈ {i | i ≠ (0 : Fin L)} := fun h => ha (congrArg Fin.val h)
    have hy : e.2 ∈ {i | i ≠ (0 : Fin L)} := by
      change e.2 ≠ 0
      intro he'
      rw [he', Fin.val_zero] at hb
      omega
    exact add_mem (add_mem (hop_even hx hy .up) (hop_even hx hy .down))
      (add_mem (hop_even hy hx .up) (hop_even hy hx .down))

theorem restM_mem (L : ℕ) [NeZero L] : restM L ∈ alg c {i | i ≠ (0 : Fin L)} := by
  exact evenAlg_le (sum_mem fun _ hi => density_even (Finset.mem_erase.mp hi).1 .spin)

theorem cut_weight (L : ℕ) [NeZero L] :
    boltzmann β (hamiltonian c Finset.univ (cutBonds L) U μ 0) =
      boltzmann β (siteH U μ 0) * boltzmann β (restH U μ L) := by
  have hd : Disjoint {(0 : Fin L)} {i | i ≠ 0} := by simp
  have h := even_comm (car L) hd (siteH_even U μ (Set.mem_singleton _)) (restH_mem U μ L)
  rw [cut_eq, boltzmann, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]
  rfl

theorem cut_numerator (L : ℕ) [NeZero L] :
    (boltzmann β (hamiltonian c Finset.univ (cutBonds L) U μ 0) *
      (spinZ c 0 * ∑ i : Fin L, spinZ c i)).trace =
      (singleProbability U μ β / 4 : ℂ) *
      partition β (hamiltonian c Finset.univ (cutBonds L) U μ 0) := by
  let S : Set (Fin L) := {0}
  let T : Set (Fin L) := {i | i ≠ 0}
  let X : Chain.Space L := spinZ c 0
  let W : Chain.Space L := boltzmann β (siteH U μ 0)
  let V := boltzmann β (restH U μ L)
  have hd : Disjoint S T := by simp [S,T]
  have hX : X ∈ evenAlg c S := density_even (Set.mem_singleton _) .spin
  have hw : W ∈ alg c S := CARTrace.exp_mem ((alg c S).smul_mem
    (evenAlg_le (siteH_even U μ (Set.mem_singleton _))) _)
  have hv : V ∈ alg c T := CARTrace.exp_mem ((alg c T).smul_mem (restH_mem U μ L) _)
  have hc : V * X = X * V := (even_comm (car L) hd hX hv).symm.eq
  have hm : (∑ i : Fin L, spinZ c i) = X + restM L :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [hm, partition, cut_weight]
  change (W * V * (X * (X + restM L))).trace = _ * (W * V).trace
  apply (div_left_inj₀ (show (Fintype.card (Conf L) : ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp
  rw [mul_div_assoc]
  change tau (W * V * (X * (X + restM L))) = _ * tau (W * V)
  have hx := evenAlg_le hX
  have h₁ : W * V * (X * X) = W * (X * X) * V := by
    rw [mul_assoc W V, ← mul_assoc V X, hc, mul_assoc X V, hc, ← mul_assoc, ← mul_assoc, ← mul_assoc W X X]
  have h₂ : W * V * (X * restM L) = (W * X) * (V * restM L) := by
    rw [mul_assoc W V, ← mul_assoc V X, hc, mul_assoc X V, mul_assoc W X]
  obtain ⟨he,hf⟩ := isolated_moments U μ β (0 : Fin L)
  rw [mul_add, mul_add, tau_add, h₁, h₂,
    tau_mul (car L) hd (mul_mem hw (mul_mem hx hx)) hv,
    tau_mul (car L) hd (mul_mem hw hx) (mul_mem hv (restM_mem L)),
    tau_mul (car L) hd hw hv, he, hf, zero_mul, add_zero, mul_assoc]

end Hubbard.Edge


module

public import Hubbard.LineTruncations
public import Hubbard.EvenCAR

/-!
# Even observables under interval dynamics and time integration

The finite segment Hamiltonian is a sum of even polynomials. The local
even subalgebra is finite dimensional, so both exponentiation and Bochner
integration preserve it in the infinite CAR algebra.
-/

@[expose] public section
noncomputable section

open NormedSpace
namespace Hubbard.Line.LR
open CARTrace

variable {a b i : ℤ} {S : Set ℤ} {n : ℕ} {A : ChainAlg}

theorem finite_even_interval (a b : ℤ) :
    FiniteDimensional ℂ (evenAlg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule := by
  let _ := finite_interval a b
  exact Submodule.finiteDimensional_of_le
    (S₂ := (alg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule)
    (fun _ h => evenAlg_le h)

theorem exp_even (ha : A ∈ evenAlg annihilate (Set.Icc a b)) :
    exp A ∈ evenAlg annihilate (Set.Icc a b) := by
  let _ : NormedAlgebra ℚ ChainAlg := .restrictScalars ℚ ℂ _
  let _ := finite_even_interval a b
  exact NormedSpace.exp_mem (R := ℂ) (s := evenAlg annihilate (Set.Icc a b))
    (evenAlg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional ha

theorem integral_even {f : ℝ → ChainAlg} (hf : Continuous f)
    (hm : ∀ s, f s ∈ evenAlg annihilate (Set.Icc a b)) (t : ℝ) :
    (∫ s in (0:ℝ)..t, f s) ∈ evenAlg annihilate (Set.Icc a b) := by
  let E := (evenAlg annihilate (Set.Icc a b)).toSubalgebra.toSubmodule
  let g : ℝ → E := fun s => ⟨f s, hm s⟩
  have hg : Continuous g := hf.subtype_mk _
  let _ : FiniteDimensional ℂ E := finite_even_interval a b
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have he := (E.subtypeL.intervalIntegral_comp_comm
    (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 t)).symm
  change E.subtypeL (∫ s in (0:ℝ)..t, g s) = (∫ s in (0:ℝ)..t, f s) at he
  rw [← he]
  exact Subtype.property _

theorem link_even (hi : i ∈ S) (hj : i+1 ∈ S) :
    boxEmbed n (link n i) ∈ evenAlg annihilate S := by
  rw [link]
  split
  · next h =>
    simp only [bond, hop, map_add, map_mul, map_star, boxEmbed_site h.1, boxEmbed_site h.2]
    have u := hop_even (c := annihilate) hi hj
    have v := hop_even (c := annihilate) hj hi
    exact add_mem (add_mem (u .up) (u .down)) (add_mem (v .up) (v .down))
  · rw [map_zero]
    exact zero_mem _

variable (p : Model)

theorem field_even (hi : i ∈ S) :
    boxEmbed n (field p n i) ∈ evenAlg annihilate S := by
  rw [field]
  split
  · next h =>
    simp only [onsite, interaction, spinZ, charge, num, hop, map_sub, map_smul, map_mul,
      map_add, map_star, map_one, boxEmbed_site h]
    have hp (s : Spin) := sub_mem (hop_even (c := annihilate) hi hi s)
      ((evenAlg annihilate S).smul_mem (one_mem _) (1/2))
    exact sub_mem (sub_mem ((evenAlg annihilate S).smul_mem (mul_mem (hp .up) (hp .down)) _)
      ((evenAlg annihilate S).smul_mem (density_even hi .charge) _))
      ((evenAlg annihilate S).smul_mem (density_even hi .spin) _)
  · rw [map_zero]
    exact zero_mem _

theorem segmentH_even (a b : ℤ) : segmentH p a b ∈ evenAlg annihilate (Set.Icc a b) := by
  obtain ⟨n, hn⟩ := (segment_local p a b).boxEmbed_eventually.exists
  rw [segmentH, ← hn, segment, map_sub, map_sum, map_sum]
  apply sub_mem
  · exact sum_mem fun i hi => field_even p (Finset.mem_Icc.mp hi)
  · apply sum_mem
    intro i hi
    rw [Finset.mem_Ico] at hi
    apply link_even <;> rw [Set.mem_Icc] <;> omega

theorem internal_even (t : ℝ) (ha : A ∈ evenAlg annihilate (Set.Icc a b)) :
    internal p a b t A ∈ evenAlg annihilate (Set.Icc a b) := by
  have h (z : ℂ) := exp_even ((evenAlg annihilate _).smul_mem (segmentH_even p a b) z)
  exact mul_mem (mul_mem (h _) ha) (h _)

end Hubbard.Line.LR

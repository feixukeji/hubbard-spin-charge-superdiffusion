module

public import Hubbard.YangianProbe

/-!
# Exact reindexing of the open-chain Yangian overlap

The finite Fock trace is expressed in terms of the same rows as the
bulk comparison. No periodic wrapping or missing endpoint is allowed.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Fock Yangian CARTrace

variable (p : Model) {L : ℕ}

def probeSum (L i : ℕ) : Mat L := ∑ a : Fin L, openProbe L i (openPos a)

def allProbes (L : ℕ) : Mat L :=
  (∑ i ∈ Finset.range L, probeSum L (i+1)) + (1/(p.U:ℂ)) • probeSum L 0

private lemma probeSum_filter (L i : ℕ) :
    probeSum L i = ∑ a ∈ Finset.univ.filter (fun a : Fin L => probeFits L i (openPos a)),
      boxProbe i (openPos a) L := by
  rw [probeSum, Finset.sum_filter]; rfl

theorem openMatch_probeJ (L : ℕ) : OpenMatches (Chain.J L .spin) (probeSum L 0) := by
  have he : probeSum L 0 =
      ∑ e ∈ Chain.openBonds L, currentAt .spin (openPos e.1) L := by
    rw [probeSum_filter]
    symm
    refine Finset.sum_bij (fun e _ => e.1) ?_
      (fun _ ha _ hb h => (openBond_left_eq ha hb).mp h) ?_ (fun _ _ => rfl)
    · intro e he
      have hh := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [probeFits,width_zero,openPos,openSites,Finset.mem_Icc]; omega
    · intro a ha
      have hh := (Finset.mem_filter.mp ha).2
      simp only [probeFits,width_zero,openPos,openSites,Finset.mem_Icc] at hh
      exact ⟨(a,⟨a.val+1,by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  rw [he, Chain.J]
  exact Matches.sum fun _ hh => openMatch_J (Finset.mem_filter.mp hh).2

theorem openMatch_probeC (a : Fin L) :
    OpenMatches (∑ b : Fin L, radial (fun _ => 1) a b • C3 annihilator a b)
      (∑ i ∈ Finset.range L, openProbe L (i+1) (openPos a)) := by
  have he : (∑ i ∈ Finset.range L, openProbe L (i+1) (openPos a)) =
      ∑ b : Fin L, radial (fun _ => 1) a b • CAt (openPos a) (openPos b) L := by
    simp only [openProbe, radial, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨a.val+i+1, by
      simp only [Finset.mem_filter,probeFits,width_succ,openSites,Finset.mem_Icc,openPos] at hi
      omega⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i _ j _ he
      have := congrArg Fin.val he
      dsimp only at this
      omega
    · intro b hb
      have hh := (Finset.mem_filter.mp hb).2
      refine ⟨b.val-a.val-1, ?_, ?_⟩
      · simp only [Finset.mem_filter,Finset.mem_range,probeFits,width_succ,openSites,
          Finset.mem_Icc,openPos]
        omega
      · apply Fin.ext
        dsimp only
        omega
    · intro i _
      rw [boxProbe]
      apply congrArg (fun b => CAt (openPos a) b L)
      simp only [openPos]
      omega
  rw [he]
  exact Matches.sum fun b _ => (openMatch_C a b).smul _

theorem openMatch_allProbes (L : ℕ) :
    OpenMatches (openY L (fun _ => 1) p.U) (allProbes p L) := by
  rw [openY,Y,bilocal,allProbes]
  refine Matches.add ?_ ((openMatch_probeJ L).smul _)
  unfold probeSum
  rw [Finset.sum_comm (s := Finset.range L)]
  exact Matches.sum fun a _ => openMatch_probeC a

lemma probeTerm_off (i : ℕ) (x z : ℤ) (h : x+z ∉ openSites L) :
    probeTerm p L i x z = 0 := by
  have hh : ¬probeFits L i (x+z) := fun h' => h h'.1
  rw [probeTerm, openProbe, openProbe, ite_eq_right hh, mul_zero]
  simp [expect, Thermal.gibbs]

lemma probeTerm_far (i : ℕ) (a : Fin L) (z : ℤ) (h : z ∉ box L) :
    probeTerm p L i (openPos a) z = 0 := by
  apply probeTerm_off
  rw [mem_box] at h
  rw [openSites,Finset.mem_Icc,openPos]
  omega

lemma probeTerm_wide (i : ℕ) (x z : ℤ) (h : L ≤ i) :
    probeTerm p L i x z = 0 := by
  have hh : ¬probeFits L i (x+z) := by
    simp only [probeFits,probeWidth,openSites,Finset.mem_Icc]; omega
  rw [probeTerm, openProbe, openProbe, ite_eq_right hh, mul_zero]
  simp [expect, Thermal.gibbs]

lemma probeTerm_sum (i : ℕ) (a : Fin L) :
    (∑ z ∈ box L, probeTerm p L i (openPos a) z) =
      ∑ b : Fin L, expect p L (openSites L)
        (openProbe L 0 (openPos a) * openProbe L i (openPos b)) := by
  have hs : (∑ z ∈ box L, probeTerm p L i (openPos a) z) =
      ∑ z ∈ (box L).filter (fun z => openPos a+z ∈ openSites L),
        probeTerm p L i (openPos a) z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    exact fun z hz hn => probeTerm_off p i _ _ fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
  rw [hs]
  symm
  refine Finset.sum_bij (fun b _ => openPos b - openPos a) ?_ ?_ ?_ ?_
  · intro b _
    refine Finset.mem_filter.mpr ⟨by rw [mem_box]; unfold openPos; omega, ?_⟩
    rw [add_sub_cancel]
    exact openPos_mem _
  · intro a' _ b' _ he
    exact openPos_injective L (sub_left_inj.mp he)
  · intro z hz
    obtain ⟨b,hb⟩ := openSite_index (Finset.mem_filter.mp hz).2
    exact ⟨b,Finset.mem_univ _,by omega⟩
  · intro b _
    rw [probeTerm, add_sub_cancel]

theorem probeAverage_sum (L i : ℕ) :
    (∑' z : ℤ, probeAverage p L i z) =
      expect p L (openSites L) (probeSum L 0 * probeSum L i) / (L:ℂ) := by
  rw [tsum_eq_sum (s := box L)]
  · unfold probeAverage probeSum
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_mul]
    simp only [probeTerm_sum, Finset.mul_sum, expect, Thermal.gibbs, Matrix.trace_sum,
      Finset.sum_div]
  · intro z hz
    simp only [probeAverage, probeTerm_far p i _ z hz, Finset.sum_const_zero, zero_div]

theorem edgeOverlap_sum (L : ℕ) :
    edgeOverlap p L =
      (∑' i : ℕ, ∑' z : ℤ, probeAverage p (L+1) (i+1) z) +
        (1/(p.U:ℂ)) * ∑' z : ℤ, probeAverage p (L+1) 0 z := by
  rw [edgeOverlap, openMatch_expect p ((openMatch_probeJ _).mul (openMatch_allProbes p _)),
    tsum_eq_sum (s := Finset.range (L+1))]
  · simp only [probeAverage_sum, allProbes, expect, Thermal.gibbs, mul_add, Finset.mul_sum,
      mul_smul_comm, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      add_div, Finset.sum_div, mul_div_assoc, Nat.cast_add, Nat.cast_one]
  · intro i hi
    have h : L+1 ≤ i+1 := by rw [Finset.mem_range] at hi; omega
    simp only [probeAverage, probeTerm_wide p (i+1) _ _ h, Finset.sum_const_zero,
      zero_div, tsum_zero]

end Hubbard.Line

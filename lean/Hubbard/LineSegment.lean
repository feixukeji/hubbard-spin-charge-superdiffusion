module

public import Hubbard.LineDynamics
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Internal interval Hamiltonians and the sharp crossing-bond norm

A bond connecting distinct sites is a sum of two one-spin hopping operators
of norm at most one. Separating the two crossing bonds leaves an operator
commuting with the full local CAR algebra, including odd observables.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock
attribute [local instance 100] LieRing.ofAssociativeRing

theorem norm_bond_le_two {L : ℕ} {x y : Fin L} (hxy : x ≠ y) :
    ‖bond annihilator x y‖ ≤ 2 := by
  have hs (s : Spin) : ‖hop annihilator x y s + hop annihilator y x s‖ ≤ 1 := by
    let a := annihilator x s
    let b := annihilator y s
    have hbb : b * b = 0 := by
      have hh := congrArg (fun z => (1/2 : ℂ) • z)
        (show b*b + b*b = 0 from (car_chain L).aa y s y s)
      simpa only [smul_zero, ← two_smul ℂ, smul_smul, show (1/2 : ℂ)*2 = 1 by norm_num,
        one_smul] using hh
    have hba : b * star a = -(star a * b) :=
      eq_neg_of_add_eq_zero_left ((car_chain L).off y s x s (.inl hxy.symm))
    have hn : hop annihilator x y s * hop annihilator x y s = 0 := by
      change star a * b * (star a * b) = 0
      rw [mul_assoc, ← mul_assoc b, hba, neg_mul, mul_assoc, hbb, mul_zero, neg_zero, mul_zero]
    have ho : IsStarOrtho (hop annihilator x y s) (star (hop annihilator x y s)) := by
      constructor <;> rw [star_star, hn]
    rw [show hop annihilator y x s = star (hop annihilator x y s) by
      rw [hop, hop, star_mul, star_star], ho.norm_add, norm_star, max_self]
    exact norm_hop x y s
  unfold bond
  rw [add_add_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hs .up) (hs .down)).trans (by norm_num))

namespace LR
variable {n : ℕ} {i a b : ℤ} {S : Set ℤ} {X : Mat n}

def field (p : Model) (n : ℕ) (i : ℤ) : Mat n :=
  if i ∈ box n then onsite n p.U p.μ p.h i else 0

def link (n : ℕ) (i : ℤ) : Mat n :=
  if i ∈ box n ∧ i+1 ∈ box n then bond annihilator (site n i) (site n (i+1)) else 0

theorem norm_link (n : ℕ) (i : ℤ) : ‖link n i‖ ≤ 2 := by
  rw [link]
  split
  · next h => exact norm_bond_le_two (fun e => by have := site_inj h.1 h.2 e; omega)
  · simp

theorem link_self (n : ℕ) (i : ℤ) : star (link n i) = link n i := by
  rw [link]
  split
  · simp only [bond, hop, star_add, star_mul, star_star]
    abel
  · exact star_zero _

theorem link_mem (hi : i ∈ S) (hj : i+1 ∈ S) : link n i ∈ supp n S := by
  rw [link]
  split
  · next h =>
    have u := hop_mem h.1 hi h.2 hj
    have v := hop_mem h.2 hj h.1 hi
    exact add_mem (add_mem (u .up) (u .down)) (add_mem (v .up) (v .down))
  · exact zero_mem _

private theorem hop_comm (hx : X ∈ supp n S) {x y : Fin (2*n+1)}
    (hi : pos x ∉ S) (hj : pos y ∉ S) (s : Spin) : Commute (hop annihilator x y s) X := by
  have hc (u v : Fin (2*n+1)) (hu : pos u ∉ S) (k : Fin (2*n+1)) (hk : pos k ∈ S)
      (t : Spin) : Commute (hop annihilator u v s) (annihilator k t) := by
    have hne : u ≠ k := fun he => hu (he.symm ▸ hk)
    rw [commute_iff_lie_eq, (car_chain _).hop_annihilate, ite_eq_right (fun he => hne he.1)]
  suffices Commute (hop annihilator x y s) X ∧ Commute (hop annihilator y x s) X from this.1
  unfold supp CARTrace.alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem _ hz =>
    obtain ⟨k, hk, t, rfl⟩ := hz
    exact ⟨hc _ _ hi _ hk _, hc _ _ hj _ hk _⟩
  | algebraMap r => exact ⟨(Algebra.commutes r _).symm, (Algebra.commutes r _).symm⟩
  | add _ _ _ _ ha hb => exact ⟨ha.1.add_right hb.1, ha.2.add_right hb.2⟩
  | mul _ _ _ _ ha hb => exact ⟨ha.1.mul_right hb.1, ha.2.mul_right hb.2⟩
  | star _ _ ha =>
    simpa only [hop, star_mul, star_star] using And.intro ha.2.star_star ha.1.star_star

theorem link_comm (hi : i ∉ S) (hj : i+1 ∉ S) (hx : X ∈ supp n S) :
    Commute (link n i) X := by
  rw [link]
  split
  · next h =>
    have h₁ : pos (site n i) ∉ S := by rwa [pos_site h.1]
    have h₂ : pos (site n (i+1)) ∉ S := by rwa [pos_site h.2]
    have u := hop_comm hx h₁ h₂
    have v := hop_comm hx h₂ h₁
    exact ((u .up).add_left (u .down)).add_left ((v .up).add_left (v .down))
  · exact Commute.zero_left _

variable (p : Model)

theorem field_self (n : ℕ) (i : ℤ) : star (field p n i) = field p n i := by
  unfold field
  split <;> simp [onsite_self]

theorem field_mem (hi : i ∈ S) : field p n i ∈ supp n S := by
  rw [field]
  split
  · next h => exact onsite_mem _ _ _ h hi
  · exact zero_mem _

theorem field_comm (hi : i ∉ S) (hx : X ∈ supp n S) : Commute (field p n i) X := by
  rw [field]
  split
  · next h =>
    have h₁ : pos (site n i) ∉ S := by rwa [pos_site h]
    have hm := hop_comm hx h₁ h₁
    have ho := Commute.one_left X
    have hv (s : Spin) := (hm s).sub_left (ho.smul_left (1/2 : ℂ))
    have hq := (((hm .up).add_left (hm .down)).sub_left ho).smul_left (1/2 : ℂ)
    have hs := ((hm .up).sub_left (hm .down)).smul_left (1/2 : ℂ)
    have hu := ((hv .up).mul_left (hv .down)).smul_left (p.U : ℂ)
    exact (hu.sub_left (hq.smul_left (2*(p.μ:ℂ)))).sub_left (hs.smul_left (2*(p.h:ℂ)))
  · exact Commute.zero_left _

theorem term_split (n : ℕ) (i : ℤ) :
    term n p.U p.μ p.h i = field p n i - link n i := by
  by_cases hi : i ∈ box n <;> simp [term, field, link, hi]

/-- Physical open-chain Hamiltonian on the sites from a through b. -/
def segment (n : ℕ) (a b : ℤ) : Mat n :=
  (∑ i ∈ Finset.Icc a b, field p n i) - ∑ i ∈ Finset.Ico a b, link n i

theorem segment_self (n : ℕ) (a b : ℤ) : star (segment p n a b) = segment p n a b := by
  simp only [segment, star_sub, star_sum, field_self, link_self]

theorem segment_mem : segment p n a b ∈ supp n (Set.Icc a b) := by
  apply sub_mem
  · exact sum_mem fun i hi => field_mem p (Finset.mem_Icc.mp hi)
  · apply sum_mem
    intro i hi
    rw [Finset.mem_Ico] at hi
    apply link_mem <;> rw [Set.mem_Icc] <;> omega

theorem segment_evolve_mem (hx : X ∈ supp n (Set.Icc a b)) (t : ℝ) :
    Thermal.evolve t (segment p n a b) X ∈ supp n (Set.Icc a b) :=
  mul_mem (mul_mem (supp_exp ((supp n _).smul_mem (segment_mem p) _)) hx)
    (supp_exp ((supp n _).smul_mem (segment_mem p) _))

/-- Both crossing bonds with the sign appropriate for internal minus full. -/
def edge (n : ℕ) (a b : ℤ) := link n (a-1) + link n b

theorem norm_edge (n : ℕ) (a b : ℤ) : ‖edge n a b‖ ≤ 4 :=
  (norm_add_le _ _).trans ((add_le_add (norm_link _ _) (norm_link _ _)).trans (by norm_num))

theorem edge_comm (hx : X ∈ supp n (Set.Icc (a+1) (b-1))) : Commute (edge n a b) X := by
  exact (link_comm (by rw [Set.mem_Icc]; omega) (by rw [Set.mem_Icc]; omega) hx).add_left
    (link_comm (by rw [Set.mem_Icc]; omega) (by rw [Set.mem_Icc]; omega) hx)

/-- The exterior terms left after taking out the crossing bonds commute
with everything on the open interval. The interval may cross a box boundary. -/
theorem exterior_comm (hab : a ≤ b) (hx : X ∈ supp n (Set.Icc a b)) :
    Commute (segment p n a b - H p n (box n) - edge n a b) X := by
  let S := box n ∪ Finset.Icc (a-1) b
  have hb : Finset.Icc (a-1) b ⊆ S := Finset.subset_union_right
  have hd : Finset.Icc a b ⊆ S := by
    intro i hi
    apply hb
    rw [Finset.mem_Icc] at hi ⊢
    omega
  have hS : H p n (box n) = H p n S := by
    have he : S ∩ box n = box n := Finset.inter_eq_right.mpr Finset.subset_union_left
    simpa only [he] using H_inter_box p n S
  have he : (∑ i ∈ Finset.Icc (a-1) b, link n i) =
      edge n a b + ∑ i ∈ Finset.Ico a b, link n i := by
    have hi : Finset.Icc (a-1) b = insert (a-1) (insert b (Finset.Ico a b)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hi, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp), edge, add_assoc]
  have hf : Commute (∑ i ∈ S \ Finset.Icc a b, field p n i) X := by
    apply Commute.sum_left
    intro i hi
    refine field_comm p ?_ hx
    exact fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_Icc.mpr h)
  have hl : Commute (∑ i ∈ S \ Finset.Icc (a-1) b, link n i) X := by
    apply Commute.sum_left
    intro i hi
    have hm := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_Icc] at hm
    exact link_comm (by rw [Set.mem_Icc]; omega) (by rw [Set.mem_Icc]; omega) hx
  rw [hS, H, segment]
  simp only [term_split, Finset.sum_sub_distrib]
  rw [← Finset.sum_sdiff hd, ← Finset.sum_sdiff hb, he]
  convert hl.sub_left hf using 1
  abel

/-- Agreement with the full Hamiltonian one site inside both endpoints. -/
theorem segment_agrees (hab : a ≤ b) (hx : X ∈ supp n (Set.Icc (a+1) (b-1))) :
    Commute (segment p n a b - H p n (box n)) X := by
  have hx' : X ∈ supp n (Set.Icc a b) := supp_mono
    (Set.Icc_subset_Icc (by omega) (by omega)) hx
  simpa only [sub_add_cancel] using (exterior_comm p hab hx').add_left (edge_comm hx)

end LR

end Hubbard.Line

module

public import Hubbard.SectorJensenAverage
public import Hubbard.SectorWeightProjection

/-!
# Removing odd observables in the physical sectors

Both projections are polynomials in longitudinal densities. They are fixed
by fermion parity. The sum of a local matrix and its parity transform lies
in the even algebra of the same support.
-/

@[expose] public section
noncomputable section

open scoped Pointwise Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Line CARTrace Fock Unitary Thermal

variable {L : ℕ} {S : Set (Fin L)} {A : Chain.Space L}

def flip (L : ℕ) : Chain.Space L ≃⋆ₐ[ℂ] Chain.Space L :=
  conjStarAlgAut ℂ _ (car_chain L).parity_unitary.choose

theorem flip_gen (i : Fin L) (s : Spin) :
    flip L (annihilator i s) = -annihilator i s :=
  (car_chain L).parity_unitary.choose_spec i s

theorem flip_letter (h : A ∈ letters annihilator S) : flip L A = -A := by
  obtain ⟨i,_,s,rfl|rfl⟩ := h
  · exact flip_gen i s
  · rw [map_star,flip_gen,star_neg]

def EvenPair (S : Set (Fin L)) (A B : Chain.Space L) : Prop :=
  A+B ∈ evenAlg annihilator S ∧
  ∀ Y ∈ letters annihilator S, Y * (A-B) ∈ evenAlg annihilator S

theorem evenPair_mul (h : A ∈ alg annihilator S) :
    ∀ B C : Chain.Space L, EvenPair S B C → EvenPair S (A*B) (flip L A*C) := by
  let G : Set (Chain.Space L) := {x | ∃ i ∈ S, ∃ s, x = annihilator i s}
  have hs : G ∪ star G ⊆ letters annihilator S := by
    rintro x (hx | hx)
    · obtain ⟨i,hi,s,rfl⟩ := hx
      exact ⟨i,hi,s,Or.inl rfl⟩
    · have h' : star x ∈ G := hx
      obtain ⟨i,hi,s,hs⟩ := h'
      exact ⟨i,hi,s,Or.inr (by rw [← hs,star_star])⟩
  have ha : A ∈ Algebra.adjoin ℂ (letters annihilator S) :=
    Algebra.adjoin_mono hs (show A ∈ Algebra.adjoin ℂ (G ∪ star G) from h)
  clear h
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    intro B C hBC
    rw [flip_letter hx, neg_mul]
    refine ⟨by rw [← sub_eq_add_neg,← mul_sub]; exact hBC.2 x hx,?_⟩
    intro y hy
    rw [sub_neg_eq_add,← mul_add,← mul_assoc]
    exact mul_mem (StarAlgebra.subset_adjoin ℂ _ ⟨_,hy,_,hx,rfl⟩) hBC.1
  | algebraMap z =>
    intro B C hBC
    rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      smul_mul_assoc,one_mul]
    refine ⟨by rw [← smul_add]; exact (evenAlg _ _).smul_mem hBC.1 z,?_⟩
    intro y hy
    rw [← smul_sub,mul_smul_comm]
    exact (evenAlg _ _).smul_mem (hBC.2 _ hy) z
  | add x y _ _ hx hy =>
    intro B C hBC
    have h₁ := hx B C hBC
    have h₂ := hy B C hBC
    rw [map_add,add_mul,add_mul]
    refine ⟨by rw [add_add_add_comm]; exact add_mem h₁.1 h₂.1,?_⟩
    intro z hz
    rw [add_sub_add_comm,mul_add]
    exact add_mem (h₁.2 _ hz) (h₂.2 _ hz)
  | mul x y _ _ hx hy =>
    intro B C hBC
    rw [map_mul,mul_assoc,mul_assoc]
    exact hx _ _ (hy B C hBC)

theorem even_part_mem (h : A ∈ alg annihilator S) :
    A + flip L A ∈ evenAlg annihilator S := by
  have he : EvenPair S 1 1 := ⟨add_mem (one_mem _) (one_mem _),
    fun _ _ => by rw [sub_self,mul_zero]; exact zero_mem _⟩
  simpa only [mul_one] using (evenPair_mul h 1 1 he).1

theorem flip_H (p : Model) (L : ℕ) : flip L (ringH p L) = ringH p L := by
  simp only [ringH,hamiltonian,bond,interaction,spinZ,charge,num,hop,map_sum,map_sub,
    map_add,map_neg,map_smul,map_one,map_mul,map_star,flip_gen,star_neg,neg_mul_neg]

theorem flip_total (b : Bool) (j : Channel) (L : ℕ) :
    flip L (total b j annihilator) = total b j annihilator := by
  unfold total
  split
  · cases j <;> simp only [density,spinZ,charge,num,hop,map_sum,map_sub,map_add,
      map_smul,map_one,map_mul,map_star,flip_gen,star_neg,neg_mul_neg]
  · exact map_zero _

theorem flip_sector (s q : Bool) (L : ℕ) :
    flip L (zeroProjection s q L) = zeroProjection s q L := by
  rw [zeroProjection,projection,map_mul,pick_map,pick_map,flip_total,flip_total]

theorem flip_expect (p : Model) (A : Chain.Space L) :
    ringExpect p (flip L A) = ringExpect p A := by
  have h : gibbs p.β (flip L (ringH p L)) (flip L A) = ringExpect p A :=
    gibbs_invariant (car_chain L).parity_unitary.choose _ _ _
  rw [flip_H] at h
  exact h

theorem flip_conditioned (p : Model) (s q : Bool) (A : Chain.Space L) :
    conditioned p (zeroProjection s q L) (flip L A) = conditioned p (zeroProjection s q L) A := by
  have h := flip_expect p (zeroProjection s q L * A)
  rw [map_mul,flip_sector] at h
  exact congrArg (· / ringExpect p (zeroProjection s q L)) h

theorem zeroProjection_isSector (s q : Bool) (p : Model) (L : ℕ) [NeZero L] :
    IsSector p (zeroProjection s q L) :=
  ⟨⟨zeroProjection_self _ _ _,zeroProjection_sq _ _ _,zeroProjection_comm _ _ _ _⟩,
    zeroProjection_shift _ _⟩

end Hubbard.Sector

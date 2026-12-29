module

public import Hubbard.SectorJensenParity
public import Hubbard.RingMixedSum

/-!
# Separating graded CAR products

The support condition on the physical ring allows odd observables.
For parity eigenvectors a spatial cut preserves both subword orders
and changes the product by at most a sign.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMixed
open Fock CARTrace Cumulant Finset Sector

variable {L k : ℕ} {S T : Set (Fin L)} {X Y Z : Chain.Space L}

def Signed (X Y : Chain.Space L) : Prop := X = Y ∨ X = -Y

theorem Signed.trans (h : Signed X Y) (h' : Signed Y Z) : Signed X Z := by
  rcases h with h|h <;> rcases h' with h'|h' <;> simp [Signed,h,h']

theorem Signed.left (h : Signed X Y) (Z : Chain.Space L) : Signed (Z*X) (Z*Y) := by
  rcases h with h|h <;> simp [Signed,h]

theorem Signed.right (h : Signed X Y) (Z : Chain.Space L) : Signed (X*Z) (Y*Z) := by
  rcases h with h|h <;> simp [Signed,h]

theorem Signed.expect_norm (h : Signed X Y) (p : Model) :
    ‖ringExpect p X‖ = ‖ringExpect p Y‖ := by
  rcases h with h|h <;> simp [h,ringExpect,Thermal.gibbs]

def Graded (X : Chain.Space L) := Signed (Sector.flip L X) X

private theorem letters_adjoin (h : X ∈ alg annihilator S) :
    X ∈ Algebra.adjoin ℂ (letters annihilator S) := by
  open scoped Pointwise in
    let G : Set (Chain.Space L) := {x | ∃ i ∈ S, ∃ s, x = annihilator i s}
    have hs : G ∪ star G ⊆ letters annihilator S := by
      rintro x (hx|hx)
      · obtain ⟨i,hi,s,rfl⟩ := hx
        exact ⟨i,hi,s,Or.inl rfl⟩
      · have h' : star x ∈ G := hx
        obtain ⟨i,hi,s,he⟩ := h'
        exact ⟨i,hi,s,Or.inr (by rw [← he,star_star])⟩
    exact Algebra.adjoin_mono hs (show X ∈ Algebra.adjoin ℂ (G ∪ star G) from h)

private theorem slide_letter (hd : Disjoint S T) (hx : X ∈ alg annihilator S)
    (hz : Z ∈ letters annihilator T) : X*Z = Z*Sector.flip L X := by
  replace hx := letters_adjoin hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => rw [letters_anti (car_chain L) hd h hz,flip_letter h,mul_neg]
  | algebraMap r => rw [AlgHomClass.commutes, Algebra.commutes r Z]
  | add _ _ _ _ ha hb => rw [map_add,add_mul,mul_add,ha,hb]
  | mul _ _ _ _ ha hb => rw [map_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]

theorem graded_swap (hd : Disjoint S T) (hx : X ∈ alg annihilator S)
    (hy : Y ∈ alg annihilator T) (hX : Graded X) (hY : Graded Y) :
    Signed (X*Y) (Y*X) := by
  replace hy := letters_adjoin hy
  rcases hX with hX|hX
  · left
    clear hY
    induction hy using Algebra.adjoin_induction with
    | mem y h => rw [slide_letter hd hx h,hX]
    | algebraMap r => exact (Algebra.commutes r X).symm
    | add _ _ _ _ ha hb => rw [add_mul,mul_add,ha,hb]
    | mul _ _ _ _ ha hb => rw [← mul_assoc,ha,mul_assoc,hb,mul_assoc]
  · have hm : X*Y = Sector.flip L Y * X := by
      clear hY
      induction hy using Algebra.adjoin_induction with
      | mem y h => rw [slide_letter hd hx h,hX,flip_letter h,mul_neg,neg_mul]
      | algebraMap r => rw [AlgHomClass.commutes]; exact (Algebra.commutes r X).symm
      | add _ _ _ _ ha hb => rw [map_add,add_mul,mul_add,ha,hb]
      | mul _ _ _ _ ha hb => rw [map_mul,← mul_assoc,ha,mul_assoc,hb,mul_assoc]
    rw [hm]
    exact Signed.right hY X

private theorem slide_prod (X : Chain.Space L) (l : List (Chain.Space L))
    (h : ∀ Y ∈ l, Signed (X*Y) (Y*X)) : Signed (X*l.prod) (l.prod*X) := by
  induction l with
  | nil => simp [Signed]
  | cons y l ih =>
    rw [List.prod_cons,← mul_assoc]
    refine ((h y (List.mem_cons_self ..)).right _).trans ?_
    rw [mul_assoc,mul_assoc]
    exact (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))).left _

private theorem split_list (P : Finset (Fin k)) (A : Fin k → Chain.Space L) (l : List (Fin k))
    (h : ∀ i ∈ l, i ∉ P → ∀ j ∈ l, j ∈ P → Signed (A i*A j) (A j*A i)) :
    Signed (l.map A).prod (((l.filter fun i => decide (i ∈ P)).map A).prod *
      ((l.filter fun i => decide (i ∉ P)).map A).prod) := by
  induction l with
  | nil => simp [Signed]
  | cons i l ih =>
    have hs := ih (fun a ha hp b hb hq => h a (List.mem_cons_of_mem _ ha) hp b
      (List.mem_cons_of_mem _ hb) hq)
    rw [List.map_cons,List.prod_cons]
    refine (hs.left _).trans ?_
    by_cases hi : i ∈ P
    · simp [Signed,hi,mul_assoc]
    · have hc := slide_prod (A i) ((l.filter fun j => decide (j ∈ P)).map A) (by
        intro Z hz
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        obtain ⟨hl,hp⟩ := List.mem_filter.mp hj
        exact h i (List.mem_cons_self ..) hi j (List.mem_cons_of_mem _ hl) (of_decide_eq_true hp))
      simpa [hi,← mul_assoc] using hc.right ((l.filter fun j => decide (j ∉ P)).map A).prod

theorem split_word {s t : Finset (Fin k)} (ht : t ⊆ s) (A : Fin k → Chain.Space L)
    (h : ∀ i ∈ s \ t, ∀ j ∈ t, Signed (A i*A j) (A j*A i)) :
    Signed (word A s) (word A t * word A (s \ t)) := by
  have hl : t.sort (· ≤ ·) = (s.sort (· ≤ ·)).filter (fun i => decide (i ∈ t)) := by
    apply t.sortedLT_sort.pairwise.eq_of_mem_iff
      (s.sortedLT_sort.pairwise.sublist List.filter_sublist)
    simp only [List.mem_filter,mem_sort,decide_eq_true_eq]
    exact fun i => ⟨fun hi => ⟨ht hi,hi⟩,fun hi => hi.2⟩
  have hr : (s \ t).sort (· ≤ ·) = (s.sort (· ≤ ·)).filter (fun i => decide (i ∉ t)) := by
    apply (s \ t).sortedLT_sort.pairwise.eq_of_mem_iff
      (s.sortedLT_sort.pairwise.sublist List.filter_sublist)
    simp
  rw [word,word,word,hl,hr]
  exact split_list t A _ fun i hi hi' j _ hj => h i (mem_sdiff.mpr ⟨(s.mem_sort _).mp hi,hi'⟩) j hj

theorem flip_mem (hx : X ∈ alg annihilator S) : Sector.flip L X ∈ alg annihilator S := by
  unfold alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,hi,s,rfl⟩ := hx
    rw [flip_gen]
    exact neg_mem (CARTrace.gen_mem hi s)
  | algebraMap r => rw [AlgHomClass.commutes]; exact (alg _ _).algebraMap_mem r
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem flip_flip (X : Chain.Space L) : Sector.flip L (Sector.flip L X) = X := by
  have hx : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => obtain ⟨i,_,s,rfl⟩ := hx; rw [flip_gen,map_neg,flip_gen,neg_neg]
  | algebraMap r => rw [AlgHomClass.commutes,AlgHomClass.commutes]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul _ _ _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | star _ _ ha => rw [map_star,map_star,ha]

theorem Graded.shift [NeZero L] (hx : Graded X) (a : Fin L) : Graded (ringShift a X) := by
  have he : Sector.flip L (ringShift a X) = ringShift a (Sector.flip L X) := by
    clear hx
    have hm : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
    unfold alg at hm
    induction hm using StarAlgebra.adjoin_induction with
    | mem x h => obtain ⟨i,_,s,rfl⟩ := h; simp [flip_gen]
    | algebraMap r => simp only [AlgHomClass.commutes]
    | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
    | mul _ _ _ _ ha hb => simp only [map_mul,ha,hb]
    | star _ _ ha => simp only [map_star,ha]
  rcases hx with hx|hx <;> simp [Graded,Signed,he,hx]

def part (b : Bool) (X : Chain.Space L) : Chain.Space L :=
  (2 : ℂ)⁻¹ • (X + if b then -Sector.flip L X else Sector.flip L X)

theorem parts_sum (X : Chain.Space L) : ∑ b, part b X = X := by
  simp only [Fintype.sum_bool,part,ite_true,Bool.false_eq_true,ite_false]
  module

theorem part_graded (b : Bool) (X : Chain.Space L) : Graded (part b X) := by
  cases b
  · left
    simp [part,flip_flip,add_comm]
  · right
    simp only [part,ite_true,map_smul,map_add,map_neg,flip_flip,← smul_neg,neg_add_rev,neg_neg]

theorem part_mem (hx : X ∈ alg annihilator S) (b : Bool) : part b X ∈ alg annihilator S := by
  apply (alg annihilator S).smul_mem
  apply add_mem hx
  split
  · exact neg_mem (flip_mem hx)
  · exact flip_mem hx

theorem norm_part (b : Bool) (X : Chain.Space L) : ‖part b X‖ ≤ ‖X‖ := by
  rw [part,norm_smul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity : (0:ℝ) ≤ 2⁻¹)).trans ?_
  split <;> simp only [norm_neg,StarAlgEquiv.norm_map] <;> linarith

theorem part_centered {p : Model} (hx : ringExpect p X = 0) (b : Bool) :
    ringExpect p (part b X) = 0 := by
  have hf := (flip_expect p X).trans hx
  cases b <;> simp only [part,ite_true,Bool.false_eq_true,ite_false,ringExpect,
    Thermal.gibbs,mul_smul_comm,mul_add,mul_neg,Matrix.trace_smul,Matrix.trace_add,
    Matrix.trace_neg,smul_eq_mul,mul_div_assoc,add_div,neg_div] at hx hf ⊢ <;> simp [hx,hf]

end Hubbard.Line.RingMixed

module

public import Hubbard.RingMixedGeometry
public import Hubbard.RingMixedParity
public import Hubbard.LineRingWindowFamily

/-!
# A radial split for labelled products on even rings

Measure the radii relative to an occupied position. A gap separates
a nonempty inner product from a nonempty exterior product. The error
depends on the maximum radius, so it can be summed over all positions
before selecting a split in the recursion.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMixed
open Fock CARTrace Cumulant Finset RingWindow

variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model)
    {A : Fin k → Chain.Space (2*n)}

def placed (A : Fin k → Chain.Space (2*n)) (f : Fin k → Fin (2*n)) (i : Fin k) :=
  ringShift (f i) (A i)

def moment (A : Fin k → Chain.Space (2*n)) (s : Finset (Fin k)) (f : Fin k → Fin (2*n)) :=
  ‖ringExpect p (word (placed A f) s)‖

theorem moment_anchor (A : Fin k → Chain.Space (2*n)) (s : Finset (Fin k))
    (f : Fin k → Fin (2*n)) (a : Fin k) :
    moment p A s f = ‖ringExpect p (word (fun i => ringShift (f i - f a) (A i)) s)‖ := by
  rw [moment,← ringShift_expect p (-f a)]
  simp only [word,placed,map_list_prod,List.map_map,Function.comp_def,← ringShift_add,
    sub_eq_neg_add]

theorem placed_support {X : Chain.Space (2*n)} (h : X ∈ evenSupp n (box R : Set ℤ))
    (i : Fin (2*n)) :
    ringShift i X ∈ alg annihilator (ringShell n (coord i) R) := by
  unfold evenSupp alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,hj,b,rfl⟩ := hx
    rw [ringShift_annihilator]
    have hm := ringShell_mem (coord_mem i) j (R := R) hj
    rw [cast_coord] at hm
    exact CARTrace.gen_mem hm b
  | algebraMap r => rw [AlgHomClass.commutes]; exact (alg _ _).algebraMap_mem r
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
  | star _ _ h₁ => rw [map_star]; exact star_mem h₁

omit [NeZero n] in
theorem word_bound (h : ∀ i, ‖A i‖ ≤ B) (s : Finset (Fin k)) :
    ‖word A s‖ ≤ B^s.card := by
  refine (norm_word_le A s).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)

private theorem gap_bound {X : Fin k → Chain.Space (2*n)} {x : Fin k → ℤ}
    (hX : ∀ i, X i ∈ alg annihilator (ringShell n (x i) R))
    (hg : ∀ i, Graded (X i)) (hb : ∀ i, ‖X i‖ ≤ B) (hB : 0 ≤ B)
    {s t : Finset (Fin k)} (ht : t ⊆ s) {r N : ℕ} (hN : 0 < N)
    (hl : ∀ i ∈ t, (x i).natAbs ≤ r)
    (hr : ∀ i ∈ s \ t, r+2*R+N ≤ (x i).natAbs) :
    ‖ringExpect p (word X s)‖ ≤ seamRate p ^ N * (2 * B^s.card) +
      ‖ringExpect p (word X t)‖ * ‖ringExpect p (word X (s \ t))‖ := by
  have hi : word X t ∈ evenSupp n (box (r+R) : Set ℤ) := by
    apply word_mem
    intro i h
    refine alg_mono (fun j hj => ?_) (hX i)
    have := hl i h
    have := hj.2
    exact mem_box.mpr (by omega)
  have ho : word X (s \ t) ∈ evenSupp n {y : ℤ | r+R+N ≤ y.natAbs} := by
    apply word_mem
    intro i h
    refine alg_mono (fun j hj => ?_) (hX i)
    change r+R+N ≤ (pos (addSite (2*n) j)).natAbs
    have := hr i h
    have := hj.1
    omega
  have he := split_word ht X (by
    intro i hi j hj
    refine graded_swap ?_ (hX i) (hX j) (hg i) (hg j)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have := hz.1
    have := hz'.2
    have := hl j hj
    have := hr i hi
    omega)
  rw [he.expect_norm p,← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  refine (ring_cluster_even p (NeZero.pos n) hi ho).trans ?_
  have hc : t.card + (s \ t).card = s.card := by
    rw [card_sdiff_of_subset ht,Nat.add_sub_of_le (card_le_card ht)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (seamRate_pos p).le _)
  rw [mul_assoc,← hc,pow_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (word_bound hb _) (word_bound hb _) (norm_nonneg _) (by positivity)) (by norm_num)

theorem moment_split (hA : ∀ i, A i ∈ evenSupp n (box R : Set ℤ))
    (hg : ∀ i, Graded (A i)) (hb : ∀ i, ‖A i‖ ≤ B) (hB : 0 ≤ B)
    {s : Finset (Fin k)} {a : Fin k} (ha : a ∈ s) (f : Fin k → Fin (2*n)) :
    moment p A s f ≤ error p R B s a f +
      ∑ t ∈ cuts s, moment p A t f * moment p A (s \ t) f := by
  let x := fun i => coord (f i - f a)
  let X := fun i => ringShift (f i - f a) (A i)
  have hX (i) : X i ∈ alg annihilator (ringShell n (x i) R) := placed_support (hA i) _
  have hg' (i) : Graded (X i) := (hg i).shift _
  have hb' (i) : ‖X i‖ ≤ B := (StarAlgEquiv.norm_map _ _).le.trans (hb i)
  let V := s.image fun i => (x i).natAbs
  have hv : V.Nonempty := ⟨_,mem_image_of_mem _ ha⟩
  let D := V.max' hv
  let N := D/s.card - 2*R
  have hd (i) (hi : i ∈ s) : (x i).natAbs ≤ D := le_max' V _ (mem_image_of_mem _ hi)
  have he : seamRate p ^ N * (2 * B^s.card) ≤ error p R B s a f :=
    decay_le_error p hB R ha f hd
  have hnonneg (t : Finset (Fin k)) (_ : t ∈ cuts s) :
      0 ≤ moment p A t f * moment p A (s \ t) f := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [moment_anchor p A s f a]
  by_cases hN : N = 0
  · refine le_add_of_le_of_nonneg (le_trans ?_ he) (sum_nonneg hnonneg)
    rw [hN,pow_zero,one_mul]
    exact ((ringExpect_contract p _).trans (word_bound hb' s)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs : 0 < s.card := card_pos.mpr ⟨a,ha⟩
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨j,hj₀,hjD,hj⟩ := exists_gap (s.image fun i => ((x i).natAbs:ℤ))
    (u := 0) (v := D) (l := s.card) (g := D/s.card) hs (by unfold N at hN'; omega)
    card_image_le (by simpa using Nat.mul_div_le D s.card)
  let t := s.filter fun i => (x i).natAbs ≤ j.toNat
  have ht : t ⊆ s := filter_subset _ _
  have hcut : t ∈ cuts s := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ht,⟨a,mem_filter.mpr ⟨ha,?_⟩⟩,?_⟩
    · simp [x,coord_zero]
    · obtain ⟨i,hi,hi'⟩ := mem_image.mp (max'_mem V hv)
      change (x i).natAbs = D at hi'
      exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => by have := (mem_filter.mp h).2; omega⟩⟩
  have hr (i) (hi : i ∈ s \ t) : j.toNat+2*R+N ≤ (x i).natAbs := by
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    have hu : ¬ (x i).natAbs ≤ j.toNat := fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
    have := hj _ (mem_image_of_mem _ hi)
    unfold N at *
    omega
  refine (gap_bound p hX hg' hb' hB ht hN' (fun i hi => (mem_filter.mp hi).2) hr).trans
    (add_le_add he ?_)
  rw [← moment_anchor p A t f a,← moment_anchor p A (s \ t) f a]
  exact single_le_sum hnonneg hcut

end Hubbard.Line.RingMixed

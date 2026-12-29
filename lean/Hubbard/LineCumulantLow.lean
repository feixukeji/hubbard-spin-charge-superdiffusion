module

public import Hubbard.CumulantLow
public import Hubbard.CumulantExponent
public import Hubbard.EvenCAR

/-!
# Separated products of centred CAR observables

Spatial separation yields a three-point bound and a four-point factorization
error on the actual infinite line. Only the factors following the first one
need to be even. In the four-point estimate the remaining reversed matching
is small because the two pair displacements have the same sign.
-/

@[expose] public section
noncomputable section
open Finset
namespace Hubbard.Line
open CARTrace Cumulant

variable {ι : Type*} [LinearOrder ι] {X : ι → ChainAlg} {S : Finset ι}
  {R : ℕ} {x y z r r' : ℤ} {c : ι → ℤ} {A B C D : ChainAlg} (p : Model)

omit [LinearOrder ι] in
theorem commutesAway_of_even
    (h : ∀ i ∈ S, X i ∈ evenAlg annihilate (around (c i) R)) :
    CommutesAway X c S R := by
  intro i hi j hj hgap
  refine even_comm car_line (Set.disjoint_left.mpr ?_) (h i hi) (evenAlg_le (h j hj))
  intro a h₁ h₂
  simp only [around,Set.mem_Icc] at h₁ h₂
  omega

theorem ordered_even_exponential (ha : A ∈ alg annihilate (around x R))
    (hx : ∀ i ∈ S, X i ∈ evenAlg annihilate (around (c i) R)) {u v : ℤ}
    (hu : u ∈ insert x (S.image c)) (hv : v ∈ insert x (S.image c))
    {M : ℝ} (hM : 1 ≤ M) (ha' : ‖A‖ ≤ M) (hx' : ∀ i ∈ S, ‖X i‖ ≤ M) :
    ‖ordered (state p) A X S‖ ≤
      Real.exp (exponent (rate p) M R * (S.card+1:ℕ) * Real.log (((S.card+1:ℕ):ℝ)+1) -
        (-Real.log (rate p)) * (v-u).toNat / (S.card+1:ℕ)) :=
  ordered_exponential p ha (fun i hi => evenAlg_le (hx i hi)) (commutesAway_of_even hx)
    hu hv hM ha' hx'

theorem translate_mem_evenAlg {U V : Set ℤ} (x : ℤ) (ha : A ∈ evenAlg annihilate U)
    (ht : ∀ i ∈ U, i+x ∈ V) : translate x A ∈ evenAlg annihilate V := by
  have hs (a : ChainAlg) (h : a ∈ letters annihilate U) :
      translate x a ∈ letters annihilate V := by
    obtain ⟨i,hi,s,h⟩ := h
    refine ⟨i+x,ht i hi,s,?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (translate_annihilate ..)
    · right
      rw [map_star, translate_annihilate]
  unfold evenAlg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem z h =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    rw [map_mul]
    exact StarAlgebra.subset_adjoin ℂ _ ⟨_,hs a ha,_,hs b hb,rfl⟩
  | algebraMap z =>
    rw [AlgHomClass.commutes]
    exact (evenAlg annihilate V).algebraMap_mem z
  | add _ _ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | mul _ _ _ _ ih ih' => rw [map_mul]; exact mul_mem ih ih'
  | star _ _ ih => rw [map_star]; exact star_mem ih

theorem translate_even_around (x : ℤ) (ha : A ∈ evenAlg annihilate (around y R)) :
    translate x A ∈ evenAlg annihilate (around (y+x) R) := by
  refine translate_mem_evenAlg x ha ?_
  intro i hi
  simp only [around,Set.mem_Icc] at hi ⊢
  omega

/-- The diameter dominates the distance between *any* pair of centres. -/
theorem ordered_even_distance (ha : A ∈ alg annihilate (around x R))
    (hx : ∀ i ∈ S, X i ∈ evenAlg annihilate (around (c i) R)) {u v : ℤ}
    (hu : u ∈ insert x (S.image c)) (hv : v ∈ insert x (S.image c)) :
    ‖ordered (state p) A X S‖ ≤
      cost S.card * ((2 * rate p ^ ((v-u).natAbs / (S.card+1) - 2*R)) *
        (‖A‖ * ∏ i ∈ S, ‖X i‖)) := by
  rcases le_total u v with h|h
  · rw [show (v-u).natAbs = (v-u).toNat by omega]
    exact ordered_diameter p ha (fun i hi => evenAlg_le (hx i hi)) (commutesAway_of_even hx) hu hv
  · rw [show (v-u).natAbs = (u-v).toNat by omega]
    exact ordered_diameter p ha (fun i hi => evenAlg_le (hx i hi)) (commutesAway_of_even hx) hv hu

theorem three_point (ha : A ∈ alg annihilate (around 0 R))
    (hb : B ∈ evenAlg annihilate (around z R))
    (hc : C ∈ evenAlg annihilate (around (z+r) R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) :
    ‖state p (A * (B*C))‖ ≤ rate p ^ (max r.natAbs z.natAbs / 3 - 2*R) *
      (64 * ‖A‖ * ‖B‖ * ‖C‖) := by
  let X : Fin 2 → ChainAlg := ![B,C]
  let c : Fin 2 → ℤ := ![z,z+r]
  have h : ∀ i ∈ univ, X i ∈ evenAlg annihilate (around (c i) R) := by
    intro i _
    fin_cases i
    · exact hb
    · exact hc
  have h0 : ∀ i, state p (X i) = 0 := by
    intro i
    fin_cases i
    · exact hb0
    · exact hc0
  have hz : z ∈ insert (0:ℤ) (univ.image c) :=
    mem_insert_of_mem (mem_image_of_mem c (mem_univ 0))
  have hr : z+r ∈ insert (0:ℤ) (univ.image c) :=
    mem_insert_of_mem (mem_image_of_mem c (mem_univ 1))
  obtain ⟨u,hu,v,hv,he⟩ : ∃ u ∈ insert (0:ℤ) (univ.image c), ∃ v ∈ insert (0:ℤ) (univ.image c),
      (v-u).natAbs = max r.natAbs z.natAbs := by
    rcases le_total r.natAbs z.natAbs with h'|h'
    · exact ⟨0,mem_insert_self ..,z,hz,by omega⟩
    · exact ⟨z,hz,z+r,hr,by omega⟩
  have hh := ordered_even_distance p ha h hu hv
  rw [ordered_three ha0 h0, he, card_univ, Fintype.card_fin, Fin.prod_univ_two] at hh
  refine hh.trans_eq ?_
  norm_num [cost, Nat.factorial,X]
  ring

theorem four_point (ha : A ∈ alg annihilate (around r R))
    (hb : B ∈ evenAlg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around z R))
    (hd : D ∈ evenAlg annihilate (around (z+r') R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) (hd0 : state p D = 0) :
    ‖state p (A * (B * (C*D))) -
      (state p (A*B) * state p (C*D) + state p (A*C) * state p (B*D) +
        state p (A*D) * state p (B*C))‖ ≤ rate p ^ (max r.natAbs z.natAbs / 4 - 2*R) *
      (768 * ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) := by
  let X : Fin 3 → ChainAlg := ![B,C,D]
  let c : Fin 3 → ℤ := ![0,z,z+r']
  have h : ∀ i ∈ univ, X i ∈ evenAlg annihilate (around (c i) R) := by
    intro i _
    fin_cases i
    · exact hb
    · exact hc
    · exact hd
  have h0 : ∀ i, state p (X i) = 0 := by
    intro i
    fin_cases i
    · exact hb0
    · exact hc0
    · exact hd0
  have hz : z ∈ insert r (univ.image c) :=
    mem_insert_of_mem (mem_image_of_mem c (mem_univ 1))
  have hu : (0:ℤ) ∈ insert r (univ.image c) :=
    mem_insert_of_mem (mem_image_of_mem c (mem_univ 0))
  obtain ⟨v,hv,he⟩ : ∃ v ∈ insert r (univ.image c), (v-0).natAbs = max r.natAbs z.natAbs := by
    rcases le_total r.natAbs z.natAbs with h'|h'
    · exact ⟨z,hz,by omega⟩
    · exact ⟨r,mem_insert_self ..,by omega⟩
  have hh := ordered_even_distance p ha h hu hv
  rw [ordered_four ha0 h0, he, card_univ, Fintype.card_fin, Fin.prod_univ_three] at hh
  refine hh.trans_eq ?_
  norm_num [cost, Nat.factorial,X]
  ring

theorem two_point (ha : A ∈ alg annihilate (around x R))
    (hb : B ∈ alg annihilate (around y R)) (ha0 : state p A = 0) :
    ‖state p (A*B)‖ ≤ rate p ^ ((y-x).natAbs - 2*R) * (2 * ‖A‖ * ‖B‖) := by
  have he : state p (A*B) = chainCov p A B := by simp only [chainCov,ha0,zero_mul,sub_zero]
  rw [he]
  by_cases h : (y-x).natAbs ≤ 2*R
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
    exact norm_chainCov_le ..
  rcases le_total x y with h'|h'
  · apply chainCov_cluster p (k := x+R) ha hb
    left
    constructor
    · exact Set.Icc_subset_Iic_self
    · intro i hi
      simp only [around,Set.mem_Icc,Set.mem_Ioi] at hi ⊢
      omega
  · apply chainCov_cluster p (k := y+R) ha hb
    right
    constructor
    · intro i hi
      simp only [around,Set.mem_Icc,Set.mem_Ioi] at hi ⊢
      omega
    · exact Set.Icc_subset_Iic_self

/-- The subtraction in the covariance removes the matching inside each
original pair. The reversed matching is small on either individual band. -/
theorem four_factor (ha : A ∈ alg annihilate (around r R))
    (hb : B ∈ evenAlg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around z R))
    (hd : D ∈ evenAlg annihilate (around (z+r') R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) (hd0 : state p D = 0)
    (hs : (0 ≤ r ∧ 0 ≤ r') ∨ (r ≤ 0 ∧ r' ≤ 0)) :
    ‖chainCov p (A*B) (C*D) - state p (A*D) * state p (B*C)‖ ≤
      rate p ^ (max r.natAbs z.natAbs / 4 - 2*R) * (772 * ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) := by
  have h := four_point p ha hb hc hd ha0 hb0 hc0 hd0
  have hp := rate_pos p
  have hrev := norm_mul_le_of_le (two_point p ha (evenAlg_le hc) ha0)
    (two_point p (evenAlg_le hb) (evenAlg_le hd) hb0)
  have hpow : max r.natAbs z.natAbs / 4 - 2*R ≤
      ((z-r).natAbs - 2*R) + ((z+r'-0).natAbs - 2*R) := by omega
  rw [mul_mul_mul_comm, ← pow_add] at hrev
  have he := hrev.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le (rate_lt_one p).le hpow) (by positivity))
  have hid (x y z w : ℂ) : x-y-w = x-(y+z+w)+z := by ring
  rw [chainCov,mul_assoc A B,hid _ _ (state p (A*C) * state p (B*D))]
  exact (norm_add_le_of_le h he).trans_eq (by ring)

end Hubbard.Line
module

public import Hubbard.BoxInclusion
public import Hubbard.LineDynamics

/-!
# Isolating a finite interval inside the line

If interactions at l and r are absent, the algebra on (l,r] is invariant.
The Gibbs expectation and complex-time evolution there only see terms with
anchors in (l,r). The identities below hold also for odd observables.
-/

@[expose] public section
noncomputable section
open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {k n : ℕ} {l r : ℤ} {D S J : Finset ℤ} {T : Set ℤ}

theorem conj_restrict (z : ℂ) (hJS : J ⊆ S)
    (hJ : ∀ i ∈ J, i ∈ T ∧ i+1 ∈ T)
    (hS : ∀ i ∈ S \ J, i ∉ T ∧ i+1 ∉ T)
    {X : Mat n} (hx : X ∈ supp n T) :
    conj p z n S X = conj p z n J X := by
  have he : H p n S = H p n J + H p n (S \ J) :=
    by rw [add_comm]; exact (Finset.sum_sdiff hJS).symm
  have hc := (H_comm p hS (H_mem (n := n) p hJ)).symm
  have hc' := (hc.smul_left z).smul_right z
  have hm := ((H_comm p hS hx).smul_left z).exp_left
  have hi : exp (z • H p n (S \ J)) * exp (-(z • H p n (S \ J))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z • H p n (S \ J))).neg_right, add_neg_cancel, exp_zero]
  rw [conj, he, smul_add, neg_add_rev, Matrix.exp_add_of_commute _ _ hc',
    Matrix.exp_add_of_commute _ _ hc'.symm.neg_left.neg_right, mul_assoc _ _ X,
    hm.eq, ← mul_assoc _ X, mul_assoc, ← mul_assoc (exp (z • H p n (S \ J))), hi, one_mul]
  rfl

/-- Terms strictly between the cuts, retaining any further deletions. -/
def coreTerms (D : Finset ℤ) (l r : ℤ) : Finset ℤ := Finset.Ioo l r \ D

lemma mem_coreTerms {i : ℤ} :
    i ∈ coreTerms D l r ↔ (l < i ∧ i < r) ∧ i ∉ D := by
  rw [coreTerms, Finset.mem_sdiff, Finset.mem_Ioo]

theorem coreTerms_mem (D : Finset ℤ) (l r : ℤ) :
    ∀ i ∈ coreTerms D l r, i ∈ Set.Ioc l r ∧ i+1 ∈ Set.Ioc l r := by
  intro i hi
  rw [mem_coreTerms] at hi
  simp only [Set.mem_Ioc]
  omega

theorem coreTerms_inside (D : Finset ℤ) (hl : l ∈ box k) (hr : r ∈ box k) :
    ∀ i ∈ coreTerms D l r, i ∈ box k ∧ i+1 ∈ box k := by
  intro i hi
  simp only [mem_coreTerms, mem_box] at hl hr hi ⊢
  omega

theorem coreTerms_eq (hl : l ∈ box n) (hr : r ∈ box n) (hlD : l ∈ D) :
    before (after (box n \ D) l) r = coreTerms D l r := by
  ext i
  simp only [before, after, Finset.mem_filter, Finset.mem_sdiff, mem_box, mem_coreTerms]
  rw [mem_box] at hl hr
  by_cases h : i = l
  · subst i
    simp [hlD]
  · constructor
    · rintro ⟨⟨⟨_, hD⟩, _⟩, _⟩
      exact ⟨by omega, hD⟩
    · rintro ⟨hi, hD⟩
      exact ⟨⟨⟨by omega, hD⟩, by omega⟩, by omega⟩

theorem expect_core (hl : l ∈ box n) (hr : r ∈ box n)
    (hlD : l ∈ D) (hrD : r ∈ D) {X : Mat n} (hx : X ∈ supp n (Set.Ioc l r)) :
    expect p n (box n \ D) X = expect p n (coreTerms D l r) X := by
  have hl' : l ∉ box n \ D := fun h => (Finset.mem_sdiff.mp h).2 hlD
  have hr' : r ∉ after (box n \ D) l :=
    fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hrD
  rw [right_at_cut p hl' (supp_mono Set.Ioc_subset_Ioi_self hx),
    left_at_cut p hr' (supp_mono Set.Ioc_subset_Iic_self hx), coreTerms_eq hl hr hlD]

theorem conj_core (z : ℂ) (hl : l ∈ box n) (hr : r ∈ box n)
    (hlD : l ∈ D) (hrD : r ∈ D) {X : Mat n} (hx : X ∈ supp n (Set.Ioc l r)) :
    conj p z n (box n \ D) X = conj p z n (coreTerms D l r) X := by
  refine conj_restrict p z ?_ (coreTerms_mem D l r) ?_ hx
  · exact fun i hi => Finset.mem_sdiff.mpr
      ⟨(coreTerms_inside D hl hr i hi).1, (mem_coreTerms.mp hi).2⟩
  · intro i hi
    obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
    have hn := (Finset.mem_sdiff.mp hi).2
    have hnot' : ¬(l < i ∧ i < r) := fun h => hnot (mem_coreTerms.mpr ⟨h, hn⟩)
    have h₁ : i ≠ l := by rintro rfl; contradiction
    have h₂ : i ≠ r := by rintro rfl; contradiction
    simp only [Set.mem_Ioc]
    omega

theorem boxInclusion_conj (z : ℂ) (hn : k ≤ n)
    (hJ : ∀ i ∈ J, i ∈ box k ∧ i+1 ∈ box k) (X : Mat k) :
    boxInclusion hn (conj p z k J X) = conj p z n J (boxInclusion hn X) := by
  have hH := (localAt_H_of_mem p hJ).same k le_rfl n hn
  have hE := (hH.smul z).exp
  exact boxInclusion_eq_of_same ((hE.mul (boxInclusion_same hn X)).mul (hH.smul z).neg.exp)

theorem boxInclusion_conj_core (z : ℂ) (hn : k ≤ n) (hl : l ∈ box k) (hr : r ∈ box k)
    (hlD : l ∈ D) (hrD : r ∈ D) {X : Mat k} (hx : X ∈ supp k (Set.Ioc l r)) :
    boxInclusion hn (conj p z k (coreTerms D l r) X) =
      conj p z n (box n \ D) (boxInclusion hn X) := by
  rw [conj_core p z (box_mono hn hl) (box_mono hn hr) hlD hrD (boxInclusion_mem hn hx)]
  exact boxInclusion_conj p z hn (coreTerms_inside D hl hr) X

theorem boxInclusion_expect_core (hn : k ≤ n) (hl : l ∈ box k) (hr : r ∈ box k)
    (hlD : l ∈ D) (hrD : r ∈ D) {X : Mat k} (hx : X ∈ supp k (Set.Ioc l r)) :
    expect p n (box n \ D) (boxInclusion hn X) = expect p k (coreTerms D l r) X := by
  rw [expect_core p (box_mono hn hl) (box_mono hn hr) hlD hrD (boxInclusion_mem hn hx)]
  have hH := (localAt_H_of_mem p (coreTerms_inside D hl hr)).same k le_rfl n hn
  exact (hH.gibbs_eq (boxInclusion_same hn X) (car_chain _) ((car_chain _).reindex (centre hn)) _).symm

end Hubbard.Line

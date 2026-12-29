module

public import Hubbard.RingCumulantExpand
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summation of mixed moments over independent positions

We keep all position coordinates even when a subword uses only a subset of
the labels. Swapping the unused coordinates in a pair of configurations
then gives the factorisation of a sum of two disjoint subword norms.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.RingMixed
open Finset Real

variable {k L : ℕ}

def cuts (s : Finset (Fin k)) :=
  s.powerset.filter fun t => t.Nonempty ∧ (s \ t).Nonempty

/-- Each pair of centred labels saves a free position, as does one
remaining centred label when their number is odd. -/
def degree (u : Fin k → Bool) (s : Finset (Fin k)) :=
  k - ((s.filter fun i => !u i).card + 1) / 2

theorem degree_univ (u : Fin k → Bool) :
    degree u univ = (univ.filter fun i => !u i).card / 2 + (univ.filter fun i => u i).card := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => u i = true)
  simp [degree] at h ⊢
  omega

theorem degree_le_split (u : Fin k → Bool) {s t : Finset (Fin k)} (ht : t ⊆ s) :
    degree u t + degree u (s \ t) ≤ degree u s + k := by
  let P := fun i => (!u i) = true
  have he : (s \ t).filter P = (s.filter P) \ (t.filter P) := by
    ext i
    simp only [mem_filter,mem_sdiff]
    tauto
  have hb : (s.filter P).card ≤ k := by simpa using card_le_univ (s.filter P)
  have ht' : t.filter P ⊆ s.filter P := filter_subset_filter _ ht
  have := card_le_card ht'
  change k - ((t.filter P).card + 1) / 2 + (k - (((s \ t).filter P).card + 1) / 2) ≤
    k - ((s.filter P).card + 1) / 2 + k
  rw [he,card_sdiff_of_subset ht']
  omega

theorem degree_erase (u : Fin k → Bool) {s : Finset (Fin k)} {a : Fin k}
    (ha : a ∈ s) (h : 2 ≤ s.card ∨ u a = true) :
    k - (s.erase a).card ≤ degree u s := by
  let P := fun i => (!u i) = true
  have hm : (s.filter P).card ≤ s.card := card_le_card (filter_subset _ _)
  have hs : 0 < s.card := card_pos.mpr ⟨a,ha⟩
  change k - (s.erase a).card ≤ k - ((s.filter P).card + 1) / 2
  rw [card_erase_of_mem ha]
  rcases h with h|h
  · omega
  have hl : (s.filter P).card < s.card := card_lt_card
    ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a,ha,by simp [P,h]⟩)
  omega

private def swapOutside (s : Finset (Fin k)) :
    ((Fin k → Fin L) × (Fin k → Fin L)) ≃ ((Fin k → Fin L) × (Fin k → Fin L)) :=
  let e := fun z : (Fin k → Fin L) × (Fin k → Fin L) =>
    (fun i => if i ∈ s then z.1 i else z.2 i, fun i => if i ∈ s then z.2 i else z.1 i)
  have hi : Function.Involutive e := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [e,h]
  ⟨e,e,hi,hi⟩

theorem independent_sum (s t : Finset (Fin k)) (hd : Disjoint s t)
    (F G : (Fin k → Fin L) → ℝ)
    (hF : ∀ f g, (∀ i ∈ s, f i = g i) → F f = F g)
    (hG : ∀ f g, (∀ i ∈ t, f i = g i) → G f = G g) :
    (∑ f, F f * G f) * (L : ℝ)^k = (∑ f, F f) * ∑ f, G f := by
  have h := Equiv.sum_comp (swapOutside (L := L) s)
    (fun z => F z.1 * G z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [Finset.sum_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun f _ => ?_
  have he (g : Fin k → Fin L) :
      F ((swapOutside s (f,g)).1) * G ((swapOutside s (f,g)).2) = F f * G f := by
    congr 1
    · apply hF
      intro i hi
      exact ite_eq_left hi
    · apply hG
      intro i hi
      exact ite_eq_right (show i ∉ s from fun h => disjoint_left.mp hd h hi)
  simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_comm]

private theorem split_cost {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    (c+2)*a^2 + (c+2)*b^2 ≤ (c+2)*(a+b)^2 - 2*(a+b) := by
  have hp : 0 ≤ a * b := by positivity
  nlinarith [mul_nonneg hc hp,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private theorem cuts_cost (s : Finset (Fin k)) (hs : s.Nonempty) :
    1 + ((cuts s).card : ℝ) ≤ exp (2*(s.card:ℝ)) := by
  have hcard : (cuts s).card ≤ 2^s.card := (card_le_card (filter_subset _ _)).trans_eq
    (card_powerset s)
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₁ : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
  calc
    _ ≤ 2 * 2^s.card := by
      have : ((cuts s).card:ℝ) ≤ 2^s.card := by exact_mod_cast hcard
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := s.card)]
    _ ≤ exp 1 * (exp 1)^s.card := mul_le_mul h₂
      (pow_le_pow_left₀ (by norm_num) h₂ _) (by positivity) (exp_pos _).le
    _ ≤ _ := by rw [← exp_nat_mul,← exp_add,exp_le_exp]; linarith

/-- Sum a recursive estimate over all proper nonempty splits. The
quadratic exponential pays for the number of possible cuts. -/
theorem sum_bound (u : Fin k → Bool) (M : Finset (Fin k) → (Fin k → Fin L) → ℝ)
    (hL : 1 ≤ L) {c : ℝ} (hc : 0 ≤ c)
    (hn : ∀ s f, 0 ≤ M s f) (he : ∀ f, M ∅ f = 1)
    (hl : ∀ s f g, (∀ i ∈ s, f i = g i) → M s f = M s g)
    (hr : ∀ s : Finset (Fin k), s.Nonempty →
      ∑ f, M s f ≤ exp (c * (s.card:ℝ)^2) * (L:ℝ)^(degree u s) +
        ∑ t ∈ cuts s, ∑ f, M t f * M (s \ t) f)
    (s : Finset (Fin k)) :
    ∑ f, M s f ≤ exp ((c+2) * (s.card:ℝ)^2) * (L:ℝ)^(degree u s) := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|hs
    · subst s
      simp [he,degree]
    let z := (c+2) * (s.card:ℝ)^2 - 2*s.card
    let K := exp z * (L:ℝ)^(degree u s)
    have hK : 0 ≤ K := by unfold K; positivity
    have hb : exp (c * (s.card:ℝ)^2) * (L:ℝ)^(degree u s) ≤ K := by
      have h₁ : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [exp_le_exp]
      unfold z
      nlinarith
    have hsplit (t : Finset (Fin k)) (ht : t ∈ cuts s) :
        ∑ f, M t f * M (s \ t) f ≤ K := by
      obtain ⟨ht,ht₁,ht₂⟩ := mem_filter.mp ht
      have ht' := mem_powerset.mp ht
      have ht₃ : t ⊂ s := by
        obtain ⟨i,hi⟩ := ht₂
        exact (ssubset_iff_of_subset ht').mpr ⟨i,mem_sdiff.mp hi⟩
      apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^k by positivity)
      rw [independent_sum t (s \ t) disjoint_sdiff_self_right _ _ (hl _) (hl _)]
      refine (mul_le_mul (ih t ht₃) (ih _ (sdiff_ssubset ht' ht₁))
        (sum_nonneg fun _ _ => hn _ _) (by positivity)).trans ?_
      unfold K
      rw [mul_mul_mul_comm,← exp_add,← pow_add,mul_assoc,← pow_add]
      refine mul_le_mul (exp_le_exp.mpr ?_) (pow_le_pow_right₀ hL' (degree_le_split u ht'))
        (by positivity) (exp_pos _).le
      have heq : (t.card:ℝ) + ((s \ t).card:ℝ) = s.card := by
        exact_mod_cast (show t.card + (s \ t).card = s.card by
          rw [card_sdiff_of_subset ht',Nat.add_sub_of_le (card_le_card ht')])
      have h := split_cost (a := t.card) (b := (s \ t).card)
        (by exact_mod_cast card_pos.mpr ht₁) (by exact_mod_cast card_pos.mpr ht₂) hc
      rw [heq] at h
      exact h
    refine (hr s hs).trans ((add_le_add hb (sum_le_sum hsplit)).trans ?_)
    rw [sum_const,nsmul_eq_mul,← one_add_mul]
    refine (mul_le_mul_of_nonneg_right (cuts_cost s hs) hK).trans_eq ?_
    unfold K z
    rw [← mul_assoc,← exp_add,add_comm,sub_add_cancel]

end Hubbard.Line.RingMixed

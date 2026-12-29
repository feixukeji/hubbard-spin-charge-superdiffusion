module

public import Hubbard.CumulantCore

/-!
# Weighted stability of ordered cumulants

Each label carries its own norm. No division by these norms is needed,
so the bounds also cover zero observables. The factorial majorant is
uniform in the number of labels and the geometry of the split.
-/

@[expose] public section
noncomputable section

open Finset
namespace Hubbard.Cumulant

variable {ι : Type*} [DecidableEq ι] {S P : Finset ι}
  {m b m' b' : Finset ι → ℂ} {a δ : ℝ} {w : ι → ℝ}

theorem cost_estimate {z : ℂ} {g : Finset ι → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hz : ‖z‖ ≤ v) (hg : ∀ T ⊂ S, ‖g T‖ ≤ 2 * cost T.card * v) :
    ‖z - ∑ T ∈ S.ssubsets, g T‖ ≤ cost S.card * v := by
  refine (norm_sub_le _ _).trans (add_le_add hz ((norm_sum_le _ _).trans
    (sum_le_sum (fun T ht => hg T (mem_ssubsets.mp ht)))) |>.trans ?_)
  rw [← sum_mul, ← mul_sum, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (cost_rec S) hv

theorem norm_connected (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ T ⊆ S, ‖m T‖ ≤ ∏ i ∈ T, w i)
    (hb : ∀ T ⊆ S, ‖b T‖ ≤ a * ∏ i ∈ T, w i) :
    ‖connected m b S‖ ≤ cost S.card * (a * ∏ i ∈ S, w i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [connected_eq]
    refine cost_estimate (mul_nonneg ha (prod_nonneg fun i _ => hw i)) (hb S (Subset.refl _))
      fun T ht => ?_
    have hT := ih T ht (fun R hr => hm R (hr.trans ht.1)) (fun R hr => hb R (hr.trans ht.1))
    rw [norm_mul]
    have hc := cost_nonneg T.card
    have hp : 0 ≤ ∏ i ∈ T, w i := prod_nonneg fun i _ => hw i
    refine (mul_le_mul hT (hm _ sdiff_subset) (norm_nonneg _) (by positivity)).trans ?_
    rw [← prod_sdiff ht.1]
    have hd : 0 ≤ ∏ i ∈ S \ T, w i := prod_nonneg fun i _ => hw i
    calc
      _ = cost T.card * (a * ((∏ i ∈ S \ T, w i) * ∏ i ∈ T, w i)) := by ring
      _ ≤ _ := by rw [mul_assoc 2]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Perturbing every submoment by at most δ times its product of norms
changes the connected term by at most δ times a factorial majorant. -/
theorem norm_connected_sub (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hm : ∀ T ⊆ S, ‖m T‖ ≤ ∏ i ∈ T, w i)
    (hb : ∀ T ⊆ S, ‖b T‖ ≤ a * ∏ i ∈ T, w i)
    (hm' : ∀ T ⊆ S, ‖m' T‖ ≤ ∏ i ∈ T, w i)
    (hd : ∀ T ⊆ S, ‖m T - m' T‖ ≤ δ * ∏ i ∈ T, w i)
    (hd' : ∀ T ⊆ S, ‖b T - b' T‖ ≤ δ * (a * ∏ i ∈ T, w i)) :
    ‖connected m b S - connected m' b' S‖ ≤ cost S.card * (δ * (a * ∏ i ∈ S, w i)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [connected_eq, connected_eq m', sub_sub_sub_comm, ← sum_sub_distrib]
    refine cost_estimate (mul_nonneg hδ (mul_nonneg ha (prod_nonneg fun i _ => hw i)))
      (hd' S (Subset.refl _)) fun T ht => ?_
    have hT := ih T ht (fun R hr => hm R (hr.trans ht.1)) (fun R hr => hb R (hr.trans ht.1))
      (fun R hr => hm' R (hr.trans ht.1)) (fun R hr => hd R (hr.trans ht.1))
      (fun R hr => hd' R (hr.trans ht.1))
    have hK := norm_connected (S := T) (m := m) (b := b) ha hw
      (fun R hr => hm R (hr.trans ht.1)) (fun R hr => hb R (hr.trans ht.1))
    have hc := cost_nonneg T.card
    have hp : 0 ≤ ∏ i ∈ T, w i := prod_nonneg fun i _ => hw i
    have he (x y z t : ℂ) : x*z - y*t = x*(z-t) + (x-y)*t := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hK (hd _ sdiff_subset) (norm_nonneg _) (by positivity))
      (mul_le_mul hT (hm' _ sdiff_subset) (norm_nonneg _) (by positivity))).trans ?_
    rw [← prod_sdiff ht.1]
    exact le_of_eq (by ring)

/-- Quantitative cancellation across any split, for arbitrarily many labels.
The distinguished factor is in the first group and S meets the other one. -/
theorem norm_connected_of_split (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hm0 : m ∅ = 1) (hP : ¬ S ⊆ P)
    (hm : ∀ T ⊆ S, ‖m T‖ ≤ ∏ i ∈ T, w i)
    (hb : ∀ T ⊆ S, ‖b T‖ ≤ a * ∏ i ∈ T, w i)
    (hd : ∀ T ⊆ S, ‖m T - m (T ∩ P) * m (T \ P)‖ ≤ δ * ∏ i ∈ T, w i)
    (hd' : ∀ T ⊆ S, ‖b T - b (T ∩ P) * m (T \ P)‖ ≤ δ * (a * ∏ i ∈ T, w i)) :
    ‖connected m b S‖ ≤ cost S.card * (δ * (a * ∏ i ∈ S, w i)) := by
  have hm' (T : Finset ι) (ht : T ⊆ S) : ‖split P m m T‖ ≤ ∏ i ∈ T, w i := by
    rw [split, norm_mul]
    exact (mul_le_mul (hm _ (inter_subset_left.trans ht)) (hm _ (sdiff_subset.trans ht))
      (norm_nonneg _) (prod_nonneg fun i _ => hw i)).trans_eq (prod_inter_mul_prod_sdiff T P w)
  have h := norm_connected_sub (b' := split P m b) ha hw hδ hm hb hm' hd hd'
  rwa [split_zero hm0 b hP, sub_zero] at h

end Hubbard.Cumulant
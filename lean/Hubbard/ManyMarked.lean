module

public import Hubbard.ManyExterior

/-!
# Cumulant decay from one marked site to a collection of exterior sites

Locate one empty gap on either side of the marked site. The submoments
use the product of the exterior norm bounds. A split of the marked
cumulant cancels the contribution of the isolated middle group.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace Finset Cumulant

variable {ι : Type*} [LinearOrder ι] {g : Gap} {A : ChainAlg} {C : ℝ}
  {S P : Finset ι} {Y : ι → ChainAlg}

theorem Exterior.word (h : ∀ i ∈ S, Exterior g (Y i) ‖Y i‖) :
    Exterior g (Cumulant.word Y S) (∏ i ∈ S, ‖Y i‖) := by
  have aux (l : List ι) (hl : ∀ i ∈ l, Exterior g (Y i) ‖Y i‖) :
      Exterior g (l.map Y).prod (l.map (fun i => ‖Y i‖)).prod := by
    induction l with
    | nil => exact Exterior.one _
    | cons i l ih =>
      exact (hl i (List.mem_cons_self ..)).mul (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  have h' := aux (S.sort (· ≤ ·)) fun i hi => h i ((S.mem_sort _).mp hi)
  rw [← List.prod_toFinset _ (S.sort_nodup (· ≤ ·)), Finset.sort_toFinset] at h'
  exact h'

theorem ordered_middle (p : Model) (ha : Exterior g A C) (hP : ¬ S ⊆ P)
    (hx : ∀ i ∈ S ∩ P, Exterior g (Y i) ‖Y i‖)
    (hy : ∀ i ∈ S \ P, Y i ∈ alg annihilate g.mid) :
    ‖ordered (state p) A Y S‖ ≤
      cost S.card * ((6 * rate p ^ g.n) * (C * ∏ i ∈ S, ‖Y i‖)) := by
  have hp := rate_pos p
  have hsplit (T : Finset ι) (ht : T ⊆ S) :
      Cumulant.word Y T = Cumulant.word Y (T ∩ P) * Cumulant.word Y (T \ P) ∧
      Exterior g (Cumulant.word Y (T ∩ P)) (∏ i ∈ T ∩ P, ‖Y i‖) ∧
      Cumulant.word Y (T \ P) ∈ alg annihilate g.mid := by
    have hl : T ∩ P ⊆ S ∩ P := fun _ h =>
      mem_inter.mpr ⟨ht (mem_inter.mp h).1,(mem_inter.mp h).2⟩
    have hr : T \ P ⊆ S \ P := fun _ h =>
      mem_sdiff.mpr ⟨ht (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    exact ⟨word_split fun i hi j hj => (hx i (hl hi)).comm (hy j (hr hj)),
      Exterior.word fun i hi => hx i (hl hi),
      Cumulant.word_mem fun i hi => hy i (hr hi)⟩
  refine norm_connected_of_split ha.nonneg (fun i => norm_nonneg (Y i)) (by positivity)
    (by rw [Cumulant.word_empty,state_one]) hP ?_ ?_ ?_ ?_
  · exact fun T _ => (norm_state_apply_le p _).trans (norm_word_le Y T)
  · exact fun T _ => (norm_state_apply_le p _).trans (norm_mul_le_of_le ha.norm (norm_word_le Y T))
  · intro T ht
    obtain ⟨he,hl,hr⟩ := hsplit T ht
    rw [he]
    refine (hl.cluster p hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_left (norm_word_le _ _)
      (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
        (prod_inter_mul_prod_sdiff T P (fun i => ‖Y i‖))
  · intro T ht
    obtain ⟨he,hl,hr⟩ := hsplit T ht
    rw [he, ← mul_assoc]
    refine ((ha.mul hl).cluster p hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_word_le _ _)
        (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
          (prod_inter_mul_prod_sdiff T P (fun i => ‖Y i‖))) ha.nonneg

def Gap.out (g : Gap) (w : ℕ) (x : ℤ) : Prop :=
  around x w ⊆ g.left ∨ around x w ⊆ g.right

theorem Gap.exterior {x : ℤ} {w : ℕ} (h : g.out w x)
    (ha : A ∈ evenAlg annihilate (around x w)) : Exterior g A ‖A‖ := by
  rcases h with h | h
  · exact Exterior.left (evenAlg_mono h ha)
  · exact Exterior.right (evenAlg_mono h ha)

theorem gaps_around {d w : ℕ} (D : Finset ℤ) (z : ℤ)
    (h : 0 < d / (D.card+1) - 2*w) :
    ∃ g : Gap, g.n = d / (D.card+1) - 2*w ∧ around z w ⊆ g.mid ∧
      (∀ x : ℤ, d ≤ (z-x).natAbs → g.out w x) ∧
      (∀ y ∈ D, g.out w y ∨ around y w ⊆ g.mid) := by
  let q := d / (D.card+1)
  have hq : 0 < q := by unfold q; omega
  have hD : (D.card+1)*q ≤ d := Nat.mul_div_le _ _
  obtain ⟨l,h₁,h₂,hl⟩ := exists_gap (insert z D) (u := z-d) (v := z) (l := D.card+1)
    (by omega) hq (card_insert_le _ _) (by omega)
  obtain ⟨r,h₃,h₄,hr⟩ := exists_gap (insert (z+d) D) (u := z) (v := z+d)
    (l := D.card+1) (by omega) hq (card_insert_le _ _) (by omega)
  have hz := (hl z (mem_insert_self ..)).resolve_left (not_le.mpr h₂)
  have hr' := (hr (z+d) (mem_insert_self ..)).resolve_left (not_le.mpr h₄)
  let g : Gap := ⟨l+w,r+w,q-2*w,h,by unfold q at *; omega⟩
  have left (x : ℤ) (hx : x ≤ l) : g.out w x := by
    left; intro i hi
    simp only [g, Gap.left, around, Set.mem_Iic,Set.mem_Icc] at hi ⊢
    omega
  have right (x : ℤ) (hx : r+q ≤ x) : g.out w x := by
    right; intro i hi
    simp only [g, Gap.right, around, Set.mem_Ioi,Set.mem_Icc] at hi ⊢
    omega
  have middle (x : ℤ) (hx : l+q ≤ x) (hx' : x ≤ r) : around x w ⊆ g.mid := by
    intro i hi
    simp only [g, Gap.mid, around, Set.mem_Icc] at hi ⊢
    omega
  refine ⟨g,rfl,middle z hz h₃,?_,?_⟩
  · intro x hx
    by_cases hx' : x ≤ l
    · exact left x hx'
    · exact right x (by omega)
  · intro y hy
    rcases hl y (mem_insert_of_mem hy) with h | h
    · exact Or.inl (left _ h)
    rcases hr y (mem_insert_of_mem hy) with h' | h'
    · exact Or.inr (middle _ h h')
    · exact Or.inl (right _ h')

structure Away {m : ℕ} (x : Fin m → ℤ) (w : ℕ) (A : ChainAlg) (C : ℝ) : Prop where
  norm : ‖A‖ ≤ C
  outside : ∀ g : Gap, (∀ i, g.out w (x i)) → Exterior g A C

theorem marked_bound {m w d : ℕ} {x : Fin m → ℤ} {c : ι → ℤ} (p : Model)
    (ha : Away x w A C) (hy : ∀ i ∈ S, Y i ∈ evenAlg annihilate (around (c i) w))
    (hmark : ∃ i ∈ S, ∀ j, d ≤ (c i - x j).natAbs) (hs : S.card ≤ 3) :
    ‖ordered (state p) A Y S‖ ≤
      cost S.card * ((6 * rate p ^ (d / 4 - 2*w)) * (C * ∏ i ∈ S, ‖Y i‖)) := by
  have hc := (norm_nonneg _).trans ha.norm
  have hcost := cost_nonneg S.card
  by_cases hd : d / 4 - 2*w = 0
  · rw [hd,pow_zero,mul_one]
    refine (norm_ordered (norm_state_apply_le p) A Y S).trans
      (mul_le_mul_of_nonneg_left ?_ hcost)
    apply le_trans (mul_le_mul_of_nonneg_right ha.norm (prod_nonneg fun _ _ => norm_nonneg _))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨i,hi,hix⟩ := hmark
  have hD : (S.image c).card + 1 ≤ 4 := by have := card_image_le (f := c) (s := S); omega
  have hle : d / 4 ≤ d / ((S.image c).card+1) := Nat.div_le_div_left hD (by omega)
  obtain ⟨g,hg,hmid,hout,hall⟩ := gaps_around (d := d) (w := w) (S.image c) (c i) (by omega)
  classical
  let P := S.filter fun j => g.out w (c j)
  have hP : ¬ S ⊆ P := by
    intro h
    have hself : c i ∈ around (c i) w := by simp [around]
    rcases (mem_filter.mp (h hi)).2 with h | h
    · exact Set.disjoint_left.mp g.lm (h hself) (hmid hself)
    · exact Set.disjoint_left.mp g.rm (h hself) (hmid hself)
  refine (ordered_middle (S := S) (Y := Y) p (ha.outside g (fun j => hout _ (hix j))) hP
    (fun j hj => Gap.exterior (mem_filter.mp (mem_inter.mp hj).2).2 (hy j (mem_inter.mp hj).1))
    ?_).trans ?_
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact alg_mono ((hall _ (mem_image_of_mem c hj)).resolve_left
      (fun h => hj' (mem_filter.mpr ⟨hj,h⟩))) (evenAlg_le (hy j hj))
  · have hp := rate_pos p
    have hpow := pow_le_pow_of_le_one hp.le (rate_lt_one p).le (show d / 4 - 2*w ≤ g.n by omega)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)) hcost

end Hubbard.Line.Many

module

public import Hubbard.RingDegree

/-!
# Skipping the constant singletons

The first tile of positive degree has a free start in the interval.
Summation in its width and degree can be truncated independently of
the size of the ring.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxSplit AuxRebuild AuxConvolution Finset
open scoped Fin.CommRing

variable {L l k : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {c : Fin L → Spin → A} (U : ℝ)

def orders (k : ℕ) := Icc 1 (min k 6)

theorem mem_orders {i : ℕ} : i ∈ orders k ↔ 1 ≤ i ∧ i ≤ k ∧ i ≤ 6 := by
  simp only [orders,mem_Icc,le_min_iff]

theorem orders_card (k : ℕ) : (orders k).card ≤ 6 := by
  rw [orders,Nat.card_Icc]; omega

variable {R : Type*} [AddCommMonoid R]

theorem trim_degrees (f : ℕ → R) (k : ℕ) (h : ∀ d, 6 < d → f d = 0) :
    ∑ d ∈ range (k+1), f d = f 0 + ∑ d ∈ orders k, f d := by
  rw [← sum_insert (show 0 ∉ orders k by simp [mem_orders])]
  symm
  apply sum_subset
  · intro d hd
    rw [mem_insert,mem_orders] at hd
    rw [mem_range]; omega
  · intro d hd hn
    rw [mem_range] at hd
    rw [mem_insert,mem_orders] at hn
    exact h d (by omega)

theorem trim_width (f : ℕ → R) (h : ∀ m ∈ Icc l L, 6 < m-l → f m = 0) :
    ∑ m ∈ Icc l L, f m =
      ∑ w ∈ range 7, if l+w ≤ L then f (l+w) else 0 := by
  rw [← sum_filter]
  calc
    _ = ∑ m ∈ Icc l L with m-l ≤ 6, f m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm h'
      exact h m hm (lt_of_not_ge fun hw => h' (mem_filter.mpr ⟨hm,hw⟩))
    _ = _ := by
      symm
      refine sum_bij (fun w _ => l+w) ?_ ?_ ?_ ?_
      · intro w hw
        rw [mem_filter,mem_range] at hw
        rw [mem_filter,mem_Icc]; omega
      · intro _ _ _ _ he; omega
      · intro m hm
        rw [mem_filter,mem_Icc] at hm
        exact ⟨m-l,by rw [mem_filter,mem_range]; omega,by omega⟩
      · intros; rfl

local notation "W₀" => W' c U (range L)
local notation "T₀" => rebuild c U (range L)

theorem constant_prefix (hc : CAR c) (hl : l < L) (k : ℕ) :
    (∑ m ∈ Icc l L, W₀ l m 0 * T₀ m L k) = T₀ (l+1) L k := by
  rw [sum_eq_single_of_mem (l+1) (mem_Icc.mpr (by omega))]
  · rw [W'_single_zero c U _ ⟨l,hl⟩,one_mul]
  · intro m hm h
    rw [mem_Icc] at hm
    rcases le_or_gt m l with hm'|hm'
    · rw [W'_empty _ _ _ hm',zero_mul]
    rw [W'_short U _ hc (by omega),zero_mul]

def heads (c : Fin L → Spin → A) (U : ℝ) (l k : ℕ) : Mat A :=
  ∑ d ∈ orders k, ∑ w ∈ range 7,
    if l+w ≤ L then W' c U (range L) l (l+w) d * rebuild c U (range L) (l+w) L (k-d) else 0

theorem skip_singleton (hc : CAR c) (hl : l < L) (k : ℕ) :
    T₀ l L k = T₀ (l+1) L k + heads c U l k := by
  have hh := AuxInsertion.without_empty c U (range L) hl.le k
  rw [δ,ite_eq_right (by simp [hl.ne]),sub_zero] at hh
  rw [← hh,product]
  have ht (m : ℕ) : conv (W₀ l m) (T₀ m L) k =
      W₀ l m 0 * T₀ m L k + ∑ d ∈ orders k, W₀ l m d * T₀ m L (k-d) := by
    exact trim_degrees _ _ fun d hd => by
      rw [AuxInsertion.tile_short U hc _ l m d (by omega),zero_mul]
  simp_rw [ht]
  rw [sum_add_distrib,constant_prefix U hc hl,sum_comm,heads]
  congr 1
  refine sum_congr rfl fun d _ => trim_width _ fun m _ hm => ?_
  rw [AuxInsertion.tile_short U hc _ l m d (by omega),zero_mul]

theorem skip_prefix (hc : CAR c) (l k : ℕ) :
    T₀ l L k = (if k = 0 then 1 else 0) + ∑ x ∈ Ico l L, heads c U x k := by
  induction he : L-l using Nat.strong_induction_on generalizing l with
  | ind j ih =>
    rcases lt_or_ge l L with h|h
    · have hs : Ico l L = insert l (Ico (l+1) L) := by
        ext i; rw [mem_insert,mem_Ico,mem_Ico]; omega
      rw [skip_singleton U hc h,ih (L-(l+1)) (by omega) _ rfl,hs,sum_insert (by simp)]
      abel
    · rw [rebuild_empty _ _ _ h,Ico_eq_empty_of_le h,sum_empty,add_zero]

theorem rebuild_zero (hc : CAR c) (l : ℕ) : T₀ l L 0 = 1 := by
  rw [skip_prefix U hc]
  simp [heads,orders]

theorem positive_start (hc : CAR c) (l : ℕ) (hk : 0 < k) :
    T₀ l L k = ∑ d ∈ orders k, ∑ w ∈ range 7, ∑ x : Fin L,
      if l ≤ x.val ∧ x.val+w ≤ L then
        W₀ x.val (x.val+w) d * T₀ (x.val+w) L (k-d) else 0 := by
  rw [skip_prefix U hc,ite_eq_right hk.ne',zero_add]
  have hx : ∑ x ∈ Ico l L, heads c U x k =
      ∑ x : Fin L, if l ≤ x.val then heads c U x.val k else 0 := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun x _ => x.val) ?_ (fun i _ j _ h => Fin.ext h) ?_ (fun _ _ => rfl)
    · exact fun x h => mem_Ico.mpr ⟨(mem_filter.mp h).2,x.isLt⟩
    · intro x h
      obtain ⟨hx,hy⟩ := mem_Ico.mp h
      exact ⟨⟨x,hy⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [hx,← sum_filter]
  unfold heads
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by by_cases hx' : l ≤ x.val <;> simp [hx']

end Hubbard.RingSeries

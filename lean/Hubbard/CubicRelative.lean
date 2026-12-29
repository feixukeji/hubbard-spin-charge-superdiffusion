module

public import Hubbard.CubicPhysical
public import Hubbard.CubicQuotient

/-!
# A relative-coordinate norm estimate at one cubic step

The square sum runs over the old sites at fixed offsets. The bound on the
number of offsets is only tested on the nonzero coefficients. In
particular it can be replaced by a layer count or a close-pair count.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {R D ℓ d M N : ℝ} {m g j : ℕ} {α : Type}

structure RelativeScale (p : Model) (R D ℓ d : ℝ) (m g : ℕ) : Prop where
  many : PhysicalScale p 10 (1/4) R
  depth : (m:ℝ)+1 ≤ 10*Real.log R
  slot : g ≤ m
  width : 1 ≤ ℓ
  nonneg : 0 ≤ D
  size : D+(2*ℓ+4) ≤ 10*R
  gap : (1/4)*R^(1/4:ℝ) ≤ d-2*ℓ-3

def Nearby (g : ℕ) (δ : ℝ) (t : OldSites m) (u : Fin j → ℤ) : Prop :=
  (∀ i k : Fin m, i < k → (t i:ℝ) + δ ≤ t k) ∧
  ∀ (i : Fin m) (k : Fin j),
    if i.val < g then (t i:ℝ) + δ ≤ u k else (u k:ℝ) + δ ≤ t i

structure TripleBound (ℓ d : ℝ) (g : ℕ) (G : OldSites m → Kernel) (N M : ℝ) : Prop where
  nonneg : 0 ≤ M
  row : ∀ r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖G t 0 r s‖^2 ≤ M^2
  count : ∀ T ⊆ window 1 ℓ ×ˢ window 1 ℓ,
    (∀ u ∈ T, ∃ t, G t 0 u.1 u.2 ≠ 0) → (T.card:ℝ) ≤ N
  near : ∀ r s t, G t 0 r s ≠ 0 → Nearby g (d-2*ℓ-3) t ![0,r,s]

structure PairBound (ℓ d : ℝ) (g : ℕ) (G : OldSites m → ℤ → ℤ → ℂ) (N M : ℝ) : Prop where
  nonneg : 0 ≤ M
  row : ∀ s (B : Finset (OldSites m)), ∑ t ∈ B, ‖G t 0 s‖^2 ≤ M^2
  count : ∀ T ⊆ window 1 ℓ,
    (∀ s ∈ T, ∃ t, G t 0 s ≠ 0) → (T.card:ℝ) ≤ N
  near : ∀ s t, G t 0 s ≠ 0 → Nearby g (d-2*ℓ-3) t ![0,s]

theorem window_bound {s : ℤ} (hs : s ∈ window 1 ℓ) : |(s:ℝ)| ≤ 2*ℓ+3 := by
  rw [window,Finset.mem_Icc] at hs
  have h : -(⌈1+2*ℓ⌉:ℝ)-1 ≤ s ∧ (s:ℝ) ≤ ⌈1+2*ℓ⌉ := by exact_mod_cast hs
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one (1+2*ℓ)]

theorem box_bound {t : OldSites m} (ht : t ∈ box m D) (i : Fin m) : |(t i:ℝ)| ≤ D+1 := by
  have h : -(⌈D⌉:ℝ) ≤ t i ∧ (t i:ℝ) ≤ ⌈D⌉ := by
    exact_mod_cast Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ht) i)
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one D]

theorem card_window (hℓ : 1 ≤ ℓ) : ((window 1 ℓ).card:ℝ) ≤ 10*ℓ := by
  rw [window,Int.card_Icc]
  have hc : 0 ≤ ⌈1+2*ℓ⌉ := Int.ceil_nonneg (by linarith)
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.ceil_lt_add_one (1+2*ℓ)]

theorem card_double_window (hℓ : 1 ≤ ℓ) :
    ((window 1 ℓ ×ˢ window 1 ℓ).card:ℝ) ≤ (10*ℓ)^2 := by
  rw [Finset.card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) (card_window hℓ) _

theorem RelativeScale.offset_bound (h : RelativeScale p R D ℓ d m g)
    (A : Finset α) (U : α → Fin j → ℤ) (G : α → OldSites m → ℂ)
    (S : Fin j → Block p 2 16) (hS : ∀ i, (S i).c = 0)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (i₀ : Fin j) (hz : ∀ u, U u i₀ = 0)
    (hw : ∀ u ∈ A, ∀ k, |(U u k:ℝ)| ≤ 2*ℓ+3)
    (hi : ∀ u v t y, G u t ≠ 0 → G v y ≠ 0 → U u = U v → u = v)
    (hM : 0 ≤ M) (hr : ∀ u (B : Finset (OldSites m)), ∑ t ∈ B, ‖G u t‖^2 ≤ M^2)
    (hc : ∀ T ⊆ A, (∀ u ∈ T, ∃ t, G u t ≠ 0) → (T.card:ℝ) ≤ N)
    (hn : ∀ u t, G u t ≠ 0 → Nearby g (d-2*ℓ-3) t (U u))
    (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖∑ u ∈ A, ∑ t ∈ box m (D+(2*ℓ+3)), G u t •
      project p (groupAt S (U u) * spinWord p a q t)‖ ≤
      physicalCost p * Real.sqrt N * M := by
  classical
  let B := box m (D+(2*ℓ+3))
  let T := A.filter fun u => ∃ t, G u t ≠ 0
  let F := fun w : α × OldSites m => G w.1 w.2
  let V := fun w : α × OldSites m => project p (groupAt S (U w.1) * spinWord p a q w.2)
  let E := (A ×ˢ B).filter fun w => F w ≠ 0
  have he : (∑ u ∈ A, ∑ t ∈ B, G u t • project p (groupAt S (U u) * spinWord p a q t)) =
      ∑ w ∈ E, F w • V w := by
    rw [← Finset.sum_product' _ _ (fun u t =>
      G u t • project p (groupAt S (U u) * spinWord p a q t))]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro w hw he
    have hz' : F w = 0 := by
      by_contra h'
      exact he (Finset.mem_filter.mpr ⟨hw,h'⟩)
    change F w • V w = 0
    rw [hz',zero_smul]
  have hE (w) (he : w ∈ E) : w.1 ∈ A ∧ w.2 ∈ B ∧ G w.1 w.2 ≠ 0 :=
    let e := Finset.mem_filter.mp he
    ⟨(Finset.mem_product.mp e.1).1,(Finset.mem_product.mp e.1).2,e.2⟩
  have ht : (T.card:ℝ) ≤ N :=
    hc T (Finset.filter_subset _ _) fun _ he => (Finset.mem_filter.mp he).2
  have hN := (Nat.cast_nonneg T.card).trans ht
  have hs : ∑ w ∈ E, ‖F w‖^2 ≤ (Real.sqrt N * M)^2 := by
    have hsub : E ⊆ T ×ˢ B := by
      intro w he
      obtain ⟨h₁,h₂,h₃⟩ := hE w he
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h₁,w.2,h₃⟩,h₂⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [Finset.sum_product,mul_pow,Real.sq_sqrt hN]
    refine (Finset.sum_le_sum (s := T) (fun u _ => hr u B)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  let X := fun w : α × OldSites m => Sum.elim (U w.1) w.2
  have hx : Set.InjOn X E := by
    intro u hu v hv he
    exact Prod.ext (hi _ _ _ _ (hE _ hu).2.2 (hE _ hv).2.2 (funext fun i =>
      congrFun he (.inl i))) (funext fun i => congrFun he (.inr i))
  rw [he,mul_assoc]
  refine h.many.2 (pivot := .inl i₀) a q S hS hj hj' h.depth hx (fun _ _ => hz _)
    ?_ ?_ g h.slot ?_ F _ (by positivity) hs
  · intro w he i
    cases i with
    | inl i => exact (hw w.1 (hE _ he).1 i).trans (by linarith [h.size,h.nonneg])
    | inr i => exact (box_bound (hE _ he).2.1 i).trans (by linarith [h.size])
  · intro w he i k hik
    exact (add_le_add_right h.gap _).trans ((hn _ _ (hE _ he).2.2).1 i k hik)
  · intro w he i k
    have hd := (hn _ _ (hE _ he).2.2).2 i k
    split <;> rename_i h'
    · rw [ite_eq_left h'] at hd
      exact (add_le_add_right h.gap _).trans hd
    · rw [ite_eq_right h'] at hd
      exact (add_le_add_right h.gap _).trans hd

end Hubbard.Line.Cubic

module

public import Hubbard.RingSeries
public import Hubbard.AuxResidual

/-! # Reading physical interval series from arbitrary sites of a labelled ring -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset AuxSplit AuxConvolution AuxRebuild AuxEndpoint AuxTile
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

def read (c : Fin L → Spin → A) (a : Fin L) (i : Fin L) := c (i+a)

omit [Algebra ℂ A] in
theorem read_car {c : Fin L → Spin → A} (hc : CAR c) (a : Fin L) : CAR (read c a) :=
  hc.reindex (Equiv.addRight a).toEmbedding

abbrev Family (L : ℕ) (A : Type*) := Fin L → Series (Mat A)

/-- An interval read from an offset of the origin is the same matrix
as that interval read from its own starting point. -/
def Coherent (X : Family L A) : Prop :=
  ∀ (a : Fin L) (l n : ℕ), l+n ≤ L → X a l (l+n) = X (a+l) 0 n

def Supported [StarModule ℂ A] (c : Fin L → Spin → A) (X : Family L A) : Prop :=
  ∀ a l r k, l ≤ r → r ≤ L → MatIn (localAlg (read c a) l r) (X a l r k)

def times (X Y : Family L A) : Family L A := fun a => X a ⋆ᵢ Y a

variable {X Y : Family L A}

private theorem sum_interval {V : Type*} [AddCommMonoid V] (l n : ℕ) (f : ℕ → V) :
    (∑ m ∈ Icc l (l+n), f m) = ∑ i ∈ Icc 0 n, f (l+i) := by
  symm
  refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro i _ j _ h; omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨i-l,mem_Icc.mpr (by omega),by omega⟩

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem Coherent.offset (h : Coherent X) (a : Fin L) (l i j : ℕ)
    (hij : i ≤ j) (hj : l+j ≤ L) : X a (l+i) (l+j) = X (a+l) i j := by
  have h₁ := h a (l+i) (j-i) (by omega)
  have h₂ := h (a+l) i (j-i) (by omega)
  rw [show l+i+(j-i) = l+j by omega,Nat.cast_add,← add_assoc] at h₁
  rw [Nat.add_sub_of_le hij] at h₂
  exact h₁.trans h₂.symm

omit [StarRing A] [Algebra ℂ A] in
theorem Coherent.times (hx : Coherent X) (hy : Coherent Y) :
    Coherent (times X Y) := by
  intro a l n hn
  funext k
  rw [RingSeries.times,RingSeries.times,product,product,sum_interval]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Icc.mp hi).2
  rw [hx a l i (by omega),hy.offset a l i n hi' hn]

omit [NeZero L] in
theorem Supported.times [StarModule ℂ A] {c : Fin L → Spin → A} (hx : Supported c X) (hy : Supported c Y) :
    Supported c (times X Y) := by
  intro a l r k _ hr
  unfold RingSeries.times product
  apply MatIn.sum
  intro m hm
  obtain ⟨hlm,hmr⟩ := mem_Icc.mp hm
  exact MatIn.convolution (fun i => (hx a l m i hlm (hmr.trans hr)).mono
    (localAlg_mono _ le_rfl hmr)) (fun i => (hy a m r i hmr hr).mono
      (localAlg_mono _ hlm le_rfl)) k

omit [StarRing A] [Algebra ℂ A] in
theorem Coherent.mark (hx : Coherent X) : Coherent (fun a => mark (X a)) := by
  intro a l n hn
  funext k
  simp only [RingSeries.mark,hx a l n hn,Nat.add_sub_cancel_left,Nat.sub_zero]

variable (c : Fin L → Spin → A) (U : ℝ)

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem slice_read (a : Fin L) (l n : ℕ) (h : l+n ≤ L) :
    slice (read c a) h = slice (read c (a+l)) (show 0+n ≤ L by omega) := by
  funext i
  unfold slice read
  apply congrArg c
  have e (b : ℕ) (hb : b+n ≤ L) : shift hb i = (b:Fin L) + (i.val:Fin L) := by
    rw [← Nat.cast_add,← shift_val hb i,Fin.cast_val_eq_self]
  rw [e l h,e 0,Nat.cast_zero,zero_add]
  abel

theorem coherent_intervalT : Coherent (fun a => intervalT (read c a) U (range L)) := by
  dsimp only [Coherent]
  intro a l n hn
  cases n with
  | zero =>
    funext k
    rw [add_zero,intervalT_empty _ _ _ le_rfl,intervalT_empty _ _ _ le_rfl]
  | succ n =>
    rw [T_slice _ U hn,slice_read]
    simpa only [zero_add] using (T_slice (read c (a+l)) U (l := 0) (n := n) (by omega)).symm

theorem coherent_W : Coherent (fun a => W (read c a) U (range L)) := by
  dsimp only [Coherent]
  intro a l n
  induction n using Nat.strong_induction_on generalizing a l with
  | ind n ih =>
    intro hn
    funext k
    by_cases h : n = 0
    · subst n
      rw [add_zero,W_empty _ _ _ le_rfl,W_empty _ _ _ le_rfl]
    have ht := coherent_intervalT c U
    have ht' (i : ℕ) (hi : i ≤ n) := ht.offset a l i n hi hn
    dsimp only [Coherent] at ht
    rw [W_eq _ _ _ (by omega),W_eq _ _ _ (by omega),ht a l n hn]
    congr 1
    symm
    refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ioo] at hi ⊢; omega
    · intro i _ j _ he; omega
    · intro m hm
      rw [mem_Ioo] at hm
      exact ⟨m-l,mem_Ioo.mpr (by omega),by omega⟩
    · intro i hi
      have hi' := (mem_Ioo.mp hi).2
      rw [ih i hi' a l (by omega),ht' i hi'.le]

def tile : Family L A := fun a => W' (read c a) U (range L)
def tiled : Family L A := fun a => rebuild (read c a) U (range L)

theorem coherent_tile : Coherent (tile c U) := by
  intro a l n hn
  funext k
  simp only [tile,W',coherent_W c U a l n hn]

theorem coherent_tiled : Coherent (tiled c U) := by
  intro a l n
  induction n using Nat.strong_induction_on generalizing a l with
  | ind n ih =>
    intro hn
    funext k
    by_cases h : n = 0
    · subst n
      rw [tiled,tiled,add_zero,rebuild_empty _ _ _ le_rfl,rebuild_empty _ _ _ le_rfl]
    unfold tiled
    rw [rebuild_eq _ _ _ (by omega),rebuild_eq _ _ _ (by omega)]
    have hw := coherent_tile c U
    dsimp only [Coherent,tile] at hw
    rw [hw a l n hn]
    congr 1
    symm
    refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ioo] at hi ⊢; omega
    · intro i _ j _ he; omega
    · intro m hm
      rw [mem_Ioo] at hm
      exact ⟨m-l,mem_Ioo.mpr (by omega),by omega⟩
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_Ioo.mp hi
      have h₁ := ih (n-i) (by omega) a (l+i) (by omega)
      have h₂ := ih (n-i) (by omega) (a+l) i (by omega)
      unfold tiled at h₁ h₂
      rw [show l+i+(n-i) = l+n by omega,Nat.cast_add,← add_assoc] at h₁
      rw [Nat.add_sub_of_le hi'.le] at h₂
      rw [hw a l i (by omega),h₁,h₂]

variable [StarModule ℂ A]

omit [NeZero L] in
theorem supported_tile : Supported c (tile c U) :=
  fun _ _ _ _ _ _ => W'_mem _ _ _ _ _ _

omit [NeZero L] in
theorem supported_tiled : Supported c (tiled c U) :=
  fun _ _ _ _ _ _ => rebuild_mem _ _ _ _ _ _

end Hubbard.RingSeries

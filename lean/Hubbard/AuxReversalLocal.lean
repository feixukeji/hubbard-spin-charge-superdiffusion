module

public import Hubbard.AuxResidual

/-!
# Physical adjoints of the marked insertion

The physical entries of each factor are even and supported in its own
interval. At a convolution cut this gives the commutation required for
the physical adjoint in the real auxiliary basis to preserve multiplication.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxReversal
open AuxSplit AuxPhysical AuxHermitian AuxTile AuxRebuild AuxEnds AuxEndpoint AuxConvolution CARTrace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {L l m r : ℕ} {c : Fin L → Spin → A}

structure Fixed (c : Fin L → Spin → A) (l r : ℕ) (X : Mat A) : Prop where
  mem : MatIn (localAlg c l r) X
  fixed : reflect X = X

namespace Fixed
variable {X Y : Mat A}

theorem zero : Fixed c l r 0 := ⟨MatIn.zero, reflect_zero⟩
theorem one : Fixed c l r 1 := ⟨MatIn.one, reflect_one⟩

theorem of_herm (h : MatIn (localAlg c l r) X) : Fixed c l r (herm X) :=
  ⟨h.hermitian, reflect_herm _⟩

theorem add (hx : Fixed c l r X) (hy : Fixed c l r Y) : Fixed c l r (X+Y) :=
  ⟨hx.mem.add hy.mem, by rw [reflect_add, hx.fixed, hy.fixed]⟩

theorem sub (hx : Fixed c l r X) (hy : Fixed c l r Y) : Fixed c l r (X-Y) := by
  refine ⟨hx.mem.sub hy.mem, eq_sub_of_add_eq ?_⟩
  have h := reflect_add (X-Y) Y
  rw [sub_add_cancel, hx.fixed, hy.fixed] at h
  exact h.symm

theorem neg (hx : Fixed c l r X) : Fixed c l r (-X) := by
  simpa only [zero_sub] using (zero (c := c) (l := l) (r := r)).sub hx

theorem sum {s : Finset ℕ} {f : ℕ → Mat A} (h : ∀ i ∈ s, Fixed c l r (f i)) :
    Fixed c l r (∑ i ∈ s, f i) :=
  ⟨MatIn.sum fun i hi => (h i hi).mem, by
    rw [reflect_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).fixed⟩

theorem mul (hx : Fixed c l m X) (hy : Fixed c m r Y) (hc : CAR c)
    (hl : l ≤ m) (hr : m ≤ r) : Fixed c l r (X*Y) :=
  ⟨(hx.mem.mono (localAlg_mono c le_rfl hr)).mul (hy.mem.mono (localAlg_mono c hl le_rfl)),
    by rw [reflect_mul (apart_of_mem hc hx.mem hy.mem), hx.fixed, hy.fixed]⟩

theorem product {F G : Series (Mat A)} (hc : CAR c)
    (hf : ∀ l r k, Fixed c l r (F l r k)) (hg : ∀ l r k, Fixed c l r (G l r k))
    (l r k : ℕ) : Fixed c l r ((F ⋆ᵢ G) l r k) := by
  refine sum fun m hm => sum fun i _ => ?_
  exact (hf l m i).mul (hg m r (k-i)) hc (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

end Fixed

variable (c) (U μ : ℝ)

theorem tile_fixed (B : Finset ℕ) (l r k : ℕ) : Fixed c l r (W' c U B l r k) :=
  ⟨W'_mem c U B l r k, reflect_W' c U B l r k⟩

theorem inverse_fixed (B : Finset ℕ) (l r k : ℕ) : Fixed c l r (inverse c U B l r k) := by
  have hd : Fixed c l r (δ l r k) := by
    unfold δ
    split
    · exact Fixed.one
    · exact Fixed.zero
  exact hd.sub (tile_fixed c U B l r k)

theorem ham_mem (l r : ℕ) : ham c U μ l r ∈ localAlg c l r := by
  have hh {x y : Fin L} (hx : x ∈ sites L l r) (hy : y ∈ sites L l r) (s : Spin) :
      hop c x y s ∈ localAlg c l r :=
    hop_even (S := (sites L l r : Set (Fin L))) hx hy s
  have hb (e : Fin L × Fin L) (he : e ∈ bonds L (Finset.range L) l r) :
      bond c e.1 e.2 ∈ localAlg c l r := by
    have h : e.1 ∈ sites L l r ∧ e.2 ∈ sites L l r := by
      simp only [bonds, sites, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      omega
    exact add_mem (add_mem (hh h.1 h.2 .up) (hh h.1 h.2 .down))
      (add_mem (hh h.2 h.1 .up) (hh h.2 h.1 .down))
  have hi (x : Fin L) (hx : x ∈ sites L l r) : interaction c x ∈ localAlg c l r := by
    have h (s : Spin) := sub_mem (hh hx hx s) ((localAlg c l r).smul_mem (one_mem _) (1/2))
    exact mul_mem (h .up) (h .down)
  have hd (q : Channel) (x : Fin L) (hx : x ∈ sites L l r) : density c q x ∈ localAlg c l r :=
    density_even (S := (sites L l r : Set (Fin L))) hx q
  exact sub_mem (sub_mem (add_mem (neg_mem (sum_mem hb)) ((localAlg c l r).smul_mem (sum_mem hi) _))
    ((localAlg c l r).smul_mem (sum_mem (hd .charge)) _))
    ((localAlg c l r).smul_mem (sum_mem (hd .spin)) _)

theorem internal_fixed (hc : CAR c) (l r k : ℕ) :
    Fixed c l r (AuxConvolution.internal c U μ l r k) := by
  have hm := rebuild_mem c U (Finset.range L) l r k
  have hk := ham_mem c U μ l r
  have hs : star (ham c U μ l r) = ham c U μ l r := hc.hamiltonian_selfAdjoint _ _ _ _ _
  unfold AuxConvolution.internal
  refine ⟨?_, by rw [reflect_deriv hs, reflect_rebuild U _ hc]⟩
  exact fun i j => (localAlg c l r).smul_mem
    (sub_mem (mul_mem hk (hm i j)) (mul_mem (hm i j) hk)) Complex.I

private theorem bilinear_local {x y : Fin L} (hx : x ∈ sites L l r) (hy : y ∈ sites L l r)
    (a : Fin 3) : bilinear c x y a ∈ localAlg c l r := by
  have he (s t : Spin) : Yangian.E c x s y t ∈ localAlg c l r :=
    StarAlgebra.subset_adjoin ℂ _
      ⟨_, ⟨x, hx, s, Or.inr rfl⟩, _, ⟨y, hy, t, Or.inl rfl⟩, rfl⟩
  fin_cases a
  · exact (localAlg c l r).smul_mem (add_mem (he .up .down) (he .down .up)) (1/2 : ℂ)
  · exact (localAlg c l r).smul_mem (sub_mem (he .up .down) (he .down .up)) (-Complex.I/2)
  · exact (localAlg c l r).smul_mem (sub_mem (he .up .up) (he .down .down)) (1/2 : ℂ)

private theorem spin_local {i : ℕ} (hl : l ≤ i) (hr : i < r) (a : Fin 3) :
    spinAt c i a ∈ localAlg c l r := by
  unfold spinAt
  split
  · next hi =>
    have hx : (⟨i,hi⟩ : Fin L) ∈ sites L l r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr⟩
    exact bilinear_local c hx hx a
  · exact zero_mem _

private theorem current_local (hr : l+1 < r) (a : Fin 3) :
    currentAt c l a ∈ localAlg c l r := by
  unfold currentAt
  split
  · next h =>
    have hx : (⟨l,by omega⟩ : Fin L) ∈ sites L l r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩
    have hy : (⟨l+1,h⟩ : Fin L) ∈ sites L l r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hr⟩
    exact (localAlg c l r).smul_mem
      (sub_mem (bilinear_local c hx hy a) (bilinear_local c hy hx a)) (-Complex.I)
  · exact zero_mem _

private theorem contact_local {i : ℕ} (hl : l ≤ i) (hi : i < r) (hr : l+1 < r) :
    MatIn (localAlg c l r) (aux (epsComm (spinAt c i) (currentAt c l))) := by
  have h (a b : Fin 3) := sub_mem (mul_mem (spin_local c hl hi a) (current_local c hr b))
    (mul_mem (current_local c hr b) (spin_local c hl hi a))
  have he (a : Fin 3) : epsComm (spinAt c i) (currentAt c l) a ∈ localAlg c l r :=
    sub_mem (h (nextAxis a) (prevAxis a)) (h (prevAxis a) (nextAxis a))
  exact MatIn.T_mem he he 1

theorem ends_fixed (l r k : ℕ) : Fixed c l r (left c U l r k) ∧ Fixed c l r (right c U l r k) := by
  have h₁ (h : r = l+1) : MatIn (localAlg c l r) (aux (spinAt c l)) := by
    have hs := spin_local c (l := l) (r := r) le_rfl (by omega)
    exact MatIn.T_mem hs hs 1
  have h₂ : Fixed c l r (if r = l+1 then herm (siteTwo c U l) else 0) := by
    split
    · next h => exact Fixed.of_herm ((h₁ h).smul _)
    · exact Fixed.zero
  have h₃ : Fixed c l r (if r = l+1 then herm (siteThree c U l) else 0) := by
    split
    · next h =>
      rw [siteThree, pow_two]
      exact Fixed.of_herm (((h₁ h).mul (h₁ h)).smul _)
    · exact Fixed.zero
  have ha : Fixed c l r (if r = l+2 then herm (bondLeft c U l) else 0) := by
    split
    · next h =>
      exact Fixed.of_herm ((contact_local c (i := l) le_rfl (by omega) (by omega)).smul _)
    · exact Fixed.zero
  have hb : Fixed c l r (if r = l+2 then herm (bondRight c U l) else 0) := by
    split
    · next h =>
      exact Fixed.of_herm ((contact_local c (i := l+1) (by omega) (by omega) (by omega)).smul _)
    · exact Fixed.zero
  have hn (P : Prop) [Decidable P] (X : Mat A) :
      -(if P then X else 0) = if P then -X else 0 := by split <;> simp
  unfold left right
  by_cases hr : r ≤ L
  · simp only [ite_eq_left hr]
    match k with
    | 0 | 1 | _+4 => exact ⟨Fixed.zero, Fixed.zero⟩
    | 2 => exact ⟨h₂, by simpa only [hn] using h₂.neg⟩
    | 3 => exact ⟨h₃.add ha, by simpa only [hn] using h₃.neg.add hb.neg⟩
  · simp only [ite_eq_right hr]
    exact ⟨Fixed.zero, Fixed.zero⟩

theorem residual_fixed (hc : CAR c) (l r k : ℕ) : Fixed c l r (residual c U μ l r k) := by
  have hv := inverse_fixed c U (Finset.range L)
  have hw := tile_fixed c U (Finset.range L)
  have hp (a b j : ℕ) := (ends_fixed c U a b j).1
  have hq (a b j : ℕ) := (ends_fixed c U a b j).2
  have hd := Fixed.product hc (Fixed.product hc hv (internal_fixed c U μ hc)) hv l r k
  exact (((hd.sub (hp l r k)).sub (hq l r k)).add (Fixed.product hc hw hp l r k)).add
    (Fixed.product hc hq hw l r k)

end Hubbard.AuxReversal

module

public import Hubbard.CubicPackedTransport

/-!
# Transversal formulas for the three-site and two-site coefficients

The current-spin term is a true two-site sum. It comes from restricting
the three-site transform to the set where the middle site is the right
endpoint of the bond, including when the bond itself has moved.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {m : ℕ} {D ℓ : ℝ} {f : Profile m} {θ : ℝ → ℝ}

theorem transport_kernel (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    Transport V D ℓ (packed θ ℓ f) (unpacked θ ℓ f) := by
  simpa only [Transport,absSum,relSum,displaced,add_zero] using
    (packed_transport (V := V) hf hi hθ hℓ (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp))

theorem transport_ordered (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    Transport V D ℓ (fun t => ordered (packed θ ℓ f t))
      (fun t => ordered (unpacked θ ℓ f t)) := by
  have hw := (transport_kernel (V := V) hf hi hθ hℓ).weight
    (fun x y _ => if x < y then 1 else 0) (by intros; simp)
  simpa only [Transport,absSum,relSum,ordered,ite_mul,one_mul,zero_mul] using hw

theorem transport_diff (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    Transport V D ℓ (fun t => diff (packed θ ℓ f t)) (fun t => diff (unpacked θ ℓ f t)) := by
  have h := (packed_transport (V := V) hf hi hθ hℓ (a := 1) (b := 0) (c := 0)
      (by simp) (by simp) (by simp)).sub (transport_kernel hf hi hθ hℓ)
  simpa only [Transport,absSum,relSum,Pi.sub_apply,diff,displaced,add_zero] using h

theorem transport_off (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    Transport V D ℓ (fun t => off (packed θ ℓ f t)) (fun t => off (unpacked θ ℓ f t)) := by
  have hw := (transport_diff (V := V) hf hi hθ hℓ).weight
    (fun x y _ => if y = x ∨ y = x+1 then 0 else sign x y) (by intros; simp [sign])
  simpa only [Transport,absSum,relSum,off,ite_mul,zero_mul] using hw

def lastCoeff (G : Kernel) : Kernel := fun x i j => if i < j then diff G x i j else 0

theorem transport_last (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) :
    Transport V D ℓ (fun t => lastCoeff (packed θ ℓ f t))
      (fun t => lastCoeff (unpacked θ ℓ f t)) := by
  have hw := (transport_diff (V := V) hf hi hθ hℓ).weight
    (fun _ i j => if i < j then 1 else 0) (by intros; simp)
  simpa only [Transport,absSum,relSum,lastCoeff,ite_mul,one_mul,zero_mul] using hw

def absPair (D ℓ : ℝ) (G : OldSites m → ℤ → ℤ → ℂ) (v : ℤ → ℤ → OldSites m → V) :=
  ∑ t ∈ box m (D+2), ∑ x ∈ window 1 ℓ, ∑ z ∈ window 1 ℓ, G t x z • v x z t

def relPair (D ℓ : ℝ) (G : OldSites m → ℤ → ℤ → ℂ) (v : ℤ → ℤ → OldSites m → V) :=
  ∑ s ∈ window 1 ℓ, ∑ t ∈ box m (D+(2*ℓ+3)), G t 0 s • v 0 s t

def Covariant₂ (v : ℤ → ℤ → OldSites m → V) : Prop :=
  ∀ (x s : ℤ) t, v x (x+s) (shifted t x) = v 0 s t

def bondShift (G : OldSites m → Kernel) (a c : ℤ) (t : OldSites m) (x z : ℤ) :=
  F (G t) (x+a) (z+c)

theorem transport_pair (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) {a c : ℤ}
    (ha : a ∈ Set.Icc (0:ℤ) 1) (hc : c ∈ Set.Icc (0:ℤ) 1)
    (v : ℤ → ℤ → OldSites m → V) (hv : Covariant₂ v) :
    absPair D ℓ (bondShift (packed θ ℓ f) a c) v =
      relPair D ℓ (bondShift (unpacked θ ℓ f) a c) v := by
  let u : ℤ → ℤ → ℤ → OldSites m → V :=
    fun x y z t => if y = x+1 then v x z t else 0
  have hu : Covariant u := by
    intro x r s t
    simp [u,hv x s t]
  have ht := packed_transport hf hi hθ hℓ ha ha hc u hu
  refine Eq.trans ?_ (ht.trans ?_)
  · unfold absPair absSum
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (x+1)]
    · simp [u,bondShift,displaced,F,show x+1+a = x+a+1 by omega]
    · intro y _ hy
      simp [u,hy]
    · intro hn
      have he : displaced (packed θ ℓ f) a a c t x (x+1) z = 0 := by
        by_contra h
        exact hn (displaced_mem hθ hℓ ha ha hc h).2.1
      rw [he,zero_smul]
  · have h1 : (1:ℤ) ∈ window 1 ℓ := by
      have h : (1:ℤ) ≤ ⌈1+2*ℓ⌉ := by
        exact_mod_cast (show (1:ℝ) ≤ ⌈1+2*ℓ⌉ by linarith [Int.le_ceil (1+2*ℓ)])
      rw [window,Finset.mem_Icc]
      omega
    rw [relSum,Finset.sum_eq_single_of_mem (1:ℤ) h1]
    · simp [relPair,bondShift,u,displaced,F,add_comm (1:ℤ) a]
    · intro y _ hy
      simp [u,hy]

theorem transport_F (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (v : ℤ → ℤ → OldSites m → V) (hv : Covariant₂ v) :
    absPair D ℓ (fun t => F (packed θ ℓ f t)) v =
      relPair D ℓ (fun t => F (unpacked θ ℓ f t)) v := by
  simpa only [absPair,relPair,bondShift,add_zero] using
    transport_pair hf hi hθ hℓ (a := 0) (c := 0) (by simp) (by simp) v hv

def bondStep (G : Kernel) (x z : ℤ) := F G x z - F G (x+1) z

def bondLast (G : Kernel) (x z : ℤ) := F G x (z+1) - F G x z

theorem transport_bondStep (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (v : ℤ → ℤ → OldSites m → V) (hv : Covariant₂ v) :
    absPair D ℓ (fun t => bondStep (packed θ ℓ f t)) v =
      relPair D ℓ (fun t => bondStep (unpacked θ ℓ f t)) v := by
  simpa only [absPair,relPair,bondStep,bondShift,add_zero,sub_smul,Finset.sum_sub_distrib]
    using congrArg₂ (· - ·) (transport_F hf hi hθ hℓ v hv)
      (transport_pair hf hi hθ hℓ (a := 1) (c := 0) (by simp) (by simp) v hv)

theorem transport_bondLast (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (v : ℤ → ℤ → OldSites m → V) (hv : Covariant₂ v) :
    absPair D ℓ (fun t => bondLast (packed θ ℓ f t)) v =
      relPair D ℓ (fun t => bondLast (unpacked θ ℓ f t)) v := by
  simpa only [absPair,relPair,bondLast,bondShift,add_zero,sub_smul,Finset.sum_sub_distrib]
    using congrArg₂ (· - ·)
      (transport_pair hf hi hθ hℓ (a := 0) (c := 1) (by simp) (by simp) v hv)
      (transport_F hf hi hθ hℓ v hv)

end Hubbard.Line.Cubic

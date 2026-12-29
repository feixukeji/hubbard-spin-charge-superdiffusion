module

public import Hubbard.CubicOrbit

/-!
# A common transversal for the cubic terms and their differences

An identity is tested against every translation-covariant vector family.
It is preserved by subtraction, order indicators and coincident-index
restrictions. The absolute window and the transversal are finite.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {m : ℕ} {D ℓ : ℝ}

def absSum (D ℓ : ℝ) (G : OldSites m → Kernel) (v : ℤ → ℤ → ℤ → OldSites m → V) :=
  ∑ t ∈ box m (D+2), ∑ x ∈ window 1 ℓ, ∑ y ∈ window 1 ℓ, ∑ z ∈ window 1 ℓ,
    G t x y z • v x y z t

def relSum (D ℓ : ℝ) (G : OldSites m → Kernel) (v : ℤ → ℤ → ℤ → OldSites m → V) :=
  ∑ r ∈ window 1 ℓ, ∑ s ∈ window 1 ℓ, ∑ t ∈ box m (D+(2*ℓ+3)),
    G t 0 r s • v 0 r s t

def Covariant (v : ℤ → ℤ → ℤ → OldSites m → V) : Prop :=
  ∀ (x r s : ℤ) t, v x (x+r) (x+s) (shifted t x) = v 0 r s t

def Transport (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (D ℓ : ℝ) (G H : OldSites m → Kernel) : Prop :=
  ∀ v : ℤ → ℤ → ℤ → OldSites m → V, Covariant v → absSum D ℓ G v = relSum D ℓ H v

variable {G H G' H' : OldSites m → Kernel}

theorem Transport.sub (h : Transport V D ℓ G H) (h' : Transport V D ℓ G' H') :
    Transport V D ℓ (G-G') (H-H') := by
  intro v hv
  simpa only [absSum,relSum,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] using
    congrArg₂ (· - ·) (h v hv) (h' v hv)

theorem Transport.weight (h : Transport V D ℓ G H) (w : Kernel)
    (hw : ∀ x r s, w x (x+r) (x+s) = w 0 r s) :
    Transport V D ℓ (fun t x y z => w x y z * G t x y z)
      (fun t x y z => w x y z * H t x y z) := by
  intro v hv
  have hc : Covariant (fun x y z t => w x y z • v x y z t) := by
    intro x r s t
    simp only [hw,hv x r s t]
  have he (a b : ℂ) (X : V) : (a*b) • X = b • a • X := by rw [mul_comm,mul_smul]
  simpa only [absSum,relSum,he] using h _ hc

omit [NormedSpace ℂ V] in
theorem sum_shift (S : Finset ℤ) (x : ℤ) (v : ℤ → V)
    (hv : ∀ i, v i ≠ 0 → i ∈ S ∧ i-x ∈ S) :
    ∑ i ∈ S, v i = ∑ r ∈ S, v (x+r) := by
  have h : ∑' i, v i = ∑ i ∈ S, v i := by
    apply tsum_eq_sum
    intro i hi
    by_contra hn
    exact hi (hv i hn).1
  rw [← h,← (Equiv.addLeft x).tsum_eq v]
  apply tsum_eq_sum
  intro r hr
  by_contra hn
  exact hr (by simpa using (hv (x+r) hn).2)

theorem absSum_offsets (G : OldSites m → Kernel) (v : ℤ → ℤ → ℤ → OldSites m → V)
    (hg : ∀ t x y z, G t x y z ≠ 0 →
      y ∈ window 1 ℓ ∧ y-x ∈ window 1 ℓ ∧ z ∈ window 1 ℓ ∧ z-x ∈ window 1 ℓ) :
    absSum D ℓ G v =
      ∑ r ∈ window 1 ℓ, ∑ s ∈ window 1 ℓ, ∑ x ∈ window 1 ℓ, ∑ t ∈ box m (D+2),
        G t x (x+r) (x+s) • v x (x+r) (x+s) t := by
  let S := window 1 ℓ
  let u := fun t x y z => G t x y z • v x y z t
  have h (t : OldSites m) (x : ℤ) :
      (∑ y ∈ S, ∑ z ∈ S, u t x y z) = ∑ r ∈ S, ∑ s ∈ S, u t x (x+r) (x+s) := by
    refine (sum_shift S x (fun y => ∑ z ∈ S, u t x y z) ?_).trans ?_
    · intro y hy
      obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hn : G t x y z ≠ 0 := fun he => hz (by simp [u,he])
      exact ⟨(hg _ _ _ _ hn).1,(hg _ _ _ _ hn).2.1⟩
    · refine Finset.sum_congr rfl fun r _ => sum_shift S x (u t x (x+r)) ?_
      intro z hz
      exact (hg t x (x+r) z (fun he => hz (by simp [u,he]))).2.2
  change (∑ t ∈ box m (D+2), ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, u t x y z) =
    ∑ r ∈ S, ∑ s ∈ S, ∑ x ∈ S, ∑ t ∈ box m (D+2), u t x (x+r) (x+s)
  simp only [h]
  rw [Finset.sum_comm]
  let U := fun x t r s => u t x (x+r) (x+s)
  have swap (a : Finset ℤ) (b : Finset (OldSites m)) (c : Finset ℤ)
      (w : ℤ → OldSites m → ℤ → V) :
      (∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, w i j k) = ∑ k ∈ c, ∑ i ∈ a, ∑ j ∈ b, w i j k := by
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [swap S (box m (D+2)) S (fun x t r => ∑ s ∈ S, U x t r s)]
  exact Finset.sum_congr rfl fun r _ => swap _ _ _ (fun x t => U x t r)

end Hubbard.Line.Cubic

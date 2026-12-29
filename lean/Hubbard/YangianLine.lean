module

public import Hubbard.YangianOpen

/-!
# Interior equations for the infinite-chain Yangian density

Reduction to two or three adjacent bonds gives exact identities in
all sufficiently large finite representatives of each local observable.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Fock
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : ℕ} {a x y b : Fin L}

private lemma adj_mem (h : x.val + 1 = y.val) : (x,y) ∈ Chain.openBonds L :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

theorem interior_S (hax : a.val+1 = x.val) (hxy : x.val+1 = y.val)
    (U μ : ℝ) (s : Spin) :
    Complex.I • ⁅Chain.H L U μ 0, S annihilator x s⁆ =
      J annihilator a x s - J annihilator x y s := by
  rw [Chain.H, transverse_continuity (car_chain L), edgeJ_sum]
where
  edgeJ_sum : (∑ e ∈ Chain.openBonds L, edgeJ annihilator e.1 e.2 x s) =
      J annihilator a x s - J annihilator x y s := by
    unfold edgeJ
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single_of_mem _ (adj_mem hax)]
      · simp
      · intro e he hne
        exact ite_eq_right (fun h => hne ((openBond_right_eq he (adj_mem hax)).mp h))
    · rw [Finset.sum_eq_single_of_mem _ (adj_mem hxy)]
      · simp
      · intro e he hne
        exact ite_eq_right (fun h => hne ((openBond_left_eq he (adj_mem hxy)).mp h))

theorem interior_dj (hax : a.val+1 = x.val) (hxy : x.val+1 = y.val)
    (hyb : y.val+1 = b.val) (U μ f : ℝ) :
    Complex.I • ⁅Chain.H L U μ f, spinCurrent annihilator x y⁆ =
      K3 annihilator x y b - K3 annihilator a x y - (U:ℂ) • A3 annihilator x y := by
  have hxy' : x ≠ y := by omega
  rw [Chain.H, dj (car_chain L) (Finset.mem_univ _) (Finset.mem_univ _) hxy',
    ← dj_local (car_chain L) (Finset.mem_univ _) (Finset.mem_univ _)
      (show a ≠ x by omega) (show a ≠ y by omega) hxy'
      (show x ≠ b by omega) (show y ≠ b by omega) U μ f,
    dj (car_chain L) (Finset.mem_univ _) (Finset.mem_univ _) hxy']
  congr 1
  symm
  apply Finset.sum_subset
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact adj_mem hax
    · exact adj_mem hxy
    · exact adj_mem hyb
  · intro e he hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have h₁ : e.1 ≠ x := fun h => hne.2.1 ((openBond_left_eq he (adj_mem hxy)).mp h)
    have h₂ : e.1 ≠ y := fun h => hne.2.2 ((openBond_left_eq he (adj_mem hyb)).mp h)
    have h₃ : e.2 ≠ x := fun h => hne.1 ((openBond_right_eq he (adj_mem hax)).mp h)
    have h₄ : e.2 ≠ y := fun h => hne.2.1 ((openBond_right_eq he (adj_mem hxy)).mp h)
    simp [hopping,h₁,h₂,h₃,h₄]

end Hubbard.Yangian

namespace Hubbard.Line
open Fock Yangian Spin

attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (x y a : ℤ) (s t : Spin) {n : ℕ}

def EAt : Family := fun n => E annihilator (site n x) s (site n y) t
def SAt : Family := fun n => S annihilator (site n x) s
def JAt : Family := fun n => J annihilator (site n x) (site n (x+1)) s
def KAt : Family := fun n => K3 annihilator (site n x) (site n (x+1)) (site n (x+2))
def AAt : Family := fun n => A3 annihilator (site n x) (site n (x+1))
def CAt : Family := fun n => C3 annihilator (site n x) (site n y)
def JSAt : Family := fun n => JS3 annihilator (site n x) (site n (x+1)) (site n y)

theorem EAt_local : Local (EAt x y s t) :=
  (local_destroy x s).adjoint.mul (local_destroy y t)

theorem SAt_local : Local (SAt x s) := EAt_local x x s (opp s)

theorem JAt_local : Local (JAt x s) :=
  ((EAt_local x (x+1) s (opp s)).sub (EAt_local (x+1) x s (opp s))).smul _

theorem KAt_local : Local (KAt x) := by
  have h (x y : ℤ) := ((EAt_local x y up up).sub (EAt_local x y down down)).smul (1/2)
  exact ((h x (x+2)).add (h (x+2) x)).sub ((densityAt_local .spin (x+1)).smul 2)

theorem JSAt_local : Local (JSAt x y) :=
  (((JAt_local x up).mul (SAt_local y down)).sub
    ((JAt_local x down).mul (SAt_local y up))).smul _

theorem AAt_local : Local (AAt x) :=
  ((((SAt_local x up).mul (JAt_local x down)).sub
    ((SAt_local x down).mul (JAt_local x up))).smul (Complex.I/2)).sub (JSAt_local x (x+1))

theorem CAt_local : Local (CAt x y) :=
  (((SAt_local x up).mul (SAt_local y down)).sub
    ((SAt_local x down).mul (SAt_local y up))).smul _

theorem EAt_translates : Translates a (EAt x y s t) (EAt (x+a) (y+a) s t) :=
  (Translates.destroy a x s).adjoint.mul (Translates.destroy a y t)

theorem SAt_translates : Translates a (SAt x s) (SAt (x+a) s) :=
  EAt_translates x x a s (opp s)

theorem JAt_translates : Translates a (JAt x s) (JAt (x+a) s) := by
  unfold JAt
  rw [show x+a+1 = x+1+a by omega]
  exact ((EAt_translates x (x+1) a s (opp s)).sub (EAt_translates (x+1) x a s (opp s))).smul _

theorem JSAt_translates : Translates a (JSAt x y) (JSAt (x+a) (y+a)) :=
  (((JAt_translates x a up).mul (SAt_translates y a down)).sub
    ((JAt_translates x a down).mul (SAt_translates y a up))).smul _

theorem KAt_translates : Translates a (KAt x) (KAt (x+a)) := by
  unfold KAt
  rw [show x+a+1 = x+1+a by omega, show x+a+2 = x+2+a by omega]
  have h (x y : ℤ) := ((EAt_translates x y a up up).sub
    (EAt_translates x y a down down)).smul (1/2)
  exact ((h x (x+2)).add (h (x+2) x)).sub ((Translates.dens a (x+1) .spin).smul 2)

end Hubbard.Line

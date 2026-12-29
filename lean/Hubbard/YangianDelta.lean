module

public import Hubbard.YangianLine

/-!
# Derivatives of the two-spin density in bulk

At distance one the two contact terms have to retain their noncommuting
order. Only spins strictly outside a current bond are interchanged with it.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Fock Yangian Spin
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : Model) (x y : ℤ) {n : ℕ}

private lemma sites_step (hn : x.natAbs+1 ≤ n) :
    (site n (x-1)).val + 1 = (site n x).val ∧
    (site n x).val + 1 = (site n (x+1)).val := by
  refine ⟨?_,site_succ x (by rw [mem_box]; omega) (by rw [mem_box]; omega)⟩
  simpa using site_succ (x-1) (n := n) (by rw [mem_box]; omega) (by rw [mem_box]; omega)

theorem spinCurrentAt_delta (hn : x.natAbs+2 ≤ n) :
    Complex.I • delta p (currentAt .spin x) n =
      KAt x n - KAt (x-1) n - (p.U:ℂ) • AAt x n := by
  obtain ⟨h₁,h₂⟩ := sites_step x (n := n) (by omega)
  have h₃ := (sites_step (x+1) (n := n) (by omega)).2
  rw [delta, H_full, currentAt, KAt, KAt, sub_add_cancel, show x-1+2 = x+1 by omega]
  rw [show x+1+1 = x+2 by omega] at h₃
  exact interior_dj h₁ h₂ h₃ p.U p.μ p.h

theorem SAt_delta (hf : p.h = 0) (hn : x.natAbs+1 ≤ n) (s : Spin) :
    Complex.I • delta p (SAt x s) n = JAt (x-1) s n - JAt x s n := by
  obtain ⟨h₁,h₂⟩ := sites_step x hn
  rw [delta, H_full, hf, JAt, sub_add_cancel]
  exact interior_S h₁ h₂ _ _ _

private def SJAt (x y : ℤ) : Family :=
  fun n => cross (S annihilator (site n y)) (J annihilator (site n x) (site n (x+1)))

private lemma SJAt_swap (hx : x ∈ box n) (hx' : x+1 ∈ box n) (hy : y ∈ box n)
    (h₁ : x ≠ y) (h₂ : x+1 ≠ y) : SJAt x y n = -JSAt x y n :=
  S_cross_J (car_chain _) (fun h => h₁ (site_inj hx hy h)) (fun h => h₂ (site_inj hx' hy h))

private lemma CAt_delta (hf : p.h = 0) (hx : x.natAbs+1 ≤ n) (hy : y.natAbs+1 ≤ n) :
    Complex.I • delta p (CAt x y) n =
      JSAt (x-1) y n - JSAt x y n + (SJAt (y-1) x n - SJAt y x n) := by
  have hd (z : ℤ) (hz : z.natAbs+1 ≤ n) (s : Spin) :
      Complex.I • ⁅H p n (box n), S annihilator (site n z) s⁆ =
        JAt (z-1) s n - JAt z s n := SAt_delta p z hf hz s
  rw [delta, CAt, C3, ← Ring.lie_def, cross_derivative]
  simp_rw [hd x hx, hd y hy]
  simp only [cross, JAt, JSAt, SJAt, JS3, sub_add_cancel, mul_sub, sub_mul, smul_sub]
  abel

/-- The contact commutator, including the two exterior currents. -/
theorem CAt_delta_one (hf : p.h = 0) (hn : x.natAbs+2 ≤ n) :
    Complex.I • delta p (CAt x (x+1)) n =
      JSAt (x-1) (x+1) n + JSAt (x+1) x n + AAt x n := by
  rw [CAt_delta p _ _ hf (by omega) (by omega), add_sub_cancel_right,
    SJAt_swap (x+1) x (by rw [mem_box]; omega) (by rw [mem_box]; omega)
      (by rw [mem_box]; omega) (by omega) (by omega)]
  change _ = _ + (SJAt x x n - JSAt x (x+1) n)
  abel

/-- Away from contact all four terms can be ordered current-first. -/
theorem CAt_delta_far (hf : p.h = 0) (hxy : x+1 < y)
    (hx : x.natAbs+1 ≤ n) (hy : y.natAbs+1 ≤ n) :
    Complex.I • delta p (CAt x y) n =
      (JSAt (x-1) y n + JSAt y x n) - (JSAt x y n + JSAt (y-1) x n) := by
  rw [CAt_delta p _ _ hf hx hy,
    SJAt_swap (y-1) x (by rw [mem_box]; omega) (by rw [mem_box]; omega)
      (by rw [mem_box]; omega) (by omega) (by omega),
    SJAt_swap y x (by rw [mem_box]; omega) (by rw [mem_box]; omega)
      (by rw [mem_box]; omega) (by omega) (by omega)]
  abel

end Hubbard.Line

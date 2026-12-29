module

public import Hubbard.LineRealTruncation
public import Hubbard.RingOpen

/-!
# Real-time truncation on the two physical fermion rings

A seam is disjoint from every interval at least two sites inside the
reference box. The same internal evolution therefore approximates the
open and the periodic evolution. The even comparison is transported back
to the actual even-dimensional chain by isometry of the CAR match.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Thermal
namespace LR

variable (p : Model) {n m r : ℕ} {X B C : Mat n} {a b : ℤ}

theorem seam_agrees (hb : IsSeam p B) (hl : -(n:ℤ)+2 ≤ a) (hr : b ≤ (n:ℤ)-2) :
    Agrees p (H p n (box n) + B) a b := by
  intro Y hy
  rw [add_sub_cancel_left]
  refine hb.supported.comm (Set.disjoint_left.mpr ?_) hy
  intro i hi hj
  rw [Set.mem_Icc] at hj
  simp only [shell, Set.mem_ofPred_eq] at hi
  omega

theorem seam_truncation (hb : IsSeam p B) (hab : a ≤ b)
    (hx : X ∈ supp n (Set.Icc a b)) (r : ℕ)
    (hl : -(n:ℤ)+2 ≤ a-r) (hr : b+r ≤ (n:ℤ)-2) (t : ℝ) :
    ‖evolve t (H p n (box n) + B) X - evolve t (segment p n (a-r) (b+r)) X‖ ≤
      ‖X‖ * ((8 * |t|) ^ (r+1) / (r+1).factorial) :=
  truncation p hab hx r (by rw [star_add, H_self, hb.self]) (seam_agrees p hb hl hr) t

theorem seam_difference (hb : IsSeam p B) (hc : IsSeam p C)
    (hx : X ∈ supp n (box m : Set ℤ)) (hn : m+r+2 ≤ n) (t : ℝ) :
    ‖evolve t (H p n (box n) + B) X - evolve t (H p n (box n) + C) X‖ ≤
      2 * ‖X‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) := by
  have hm : X ∈ supp n (Set.Icc (-(m:ℤ)) m) :=
    supp_mono (fun i hi => mem_box.mp hi) hx
  have he {Y : Mat n} (hy : IsSeam p Y) :
      ‖evolve t (H p n (box n) + Y) X -
        evolve t (segment p n (-(m:ℤ)-r) (m+r)) X‖ ≤
        ‖X‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) :=
    truncation_exp p (by omega) hm r (by rw [star_add, H_self, hy.self])
      (seam_agrees p hy (by omega) (by omega)) t
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (evolve t (segment p n (-(m:ℤ)-r) (m+r)) X) _).trans ?_
  rw [norm_sub_rev _ (evolve t (H p n (box n) + C) X), mul_assoc,
    two_mul (‖X‖ * Real.exp _)]
  exact add_le_add (he hb) (he hc)

theorem ring_open_evolve_odd (hx : X ∈ supp n (box m : Set ℤ)) (hn : m+r+2 ≤ n) (t : ℝ) :
    ‖evolve t (ringH p (2*n+1)) X - evolve t (Chain.H (2*n+1) p.U p.μ p.h) X‖ ≤
      2 * ‖X‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) := by
  rw [ringH_odd, ← H_full]
  simpa only [add_zero] using seam_difference p (oddSeam_isSeam p n) (zero_isSeam p n) hx hn t

theorem ring_open_evolve_even (hx : X ∈ supp n (box m : Set ℤ)) (hn : m+r+2 ≤ n) (t : ℝ) :
    ‖evolve t (ringH p (2*n)) (evenRead X) -
      evolve t (Chain.H (2*n) p.U p.μ p.h) (evenRead X)‖ ≤
      2 * ‖evenRead X‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) := by
  have hx' := evenRead_matches hx (show m < n by omega)
  have ht {K : Chain.Space (2*n)} {L : Mat n} (h : EvenMatches K L) :
      EvenMatches (evolve t K (evenRead X)) (evolve t L X) :=
    (((h.smul _).exp).mul hx').mul ((h.smul _).exp)
  rw [evenMatches_norm_eq ((ht (ringH_even p (by omega))).sub (ht (openH_even p (by omega)))),
    evenMatches_norm_eq hx']
  exact seam_difference p (evenSeam_isSeam p (by omega)) (evenOpenSeam_isSeam p (by omega)) hx hn t

end LR

end Hubbard.Line

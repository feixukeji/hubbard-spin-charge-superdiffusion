module

public import Hubbard.LineWardIntegral
public import Hubbard.LineTotalCorr
public import Hubbard.ChainEmbedding

/-!
# Green–Kubo identity for the thermodynamic Hubbard correlation

The finite-volume currents are the CAR currents of the completed chain.
Two discrete integrations by parts on the absolutely convergent spatial
moments move the Laplacian to the quadratic weight. The weighted initial
slope is summable as the difference of two summable sequences and cancels
by oddness. No time-reversal or spatial-reflection assumption is required.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line
open Fock

variable (p : Model) (q : Channel)

theorem currentOp_eq (x : ℤ) :
    currentOp q x = current annihilate q x (x+1) := by
  let n := x.natAbs + 1
  have hi : x ∈ box n := by rw [mem_box]; unfold n; omega
  have hj : x+1 ∈ box n := by rw [mem_box]; unfold n; omega
  have he : boxEmbed n (currentAt q x n) = currentOp q x :=
    (currentAt_localAt q x hi hj).boxEmbed_eq le_rfl
  rw [← he]
  cases q <;> simp only [currentAt, current, spinCurrent, chargeCurrent, flux, hop, map_smul,
    map_sub, map_add, map_mul, map_star, boxEmbed_site hi, boxEmbed_site hj]

theorem densityOp_eq (x : ℤ) : densityOp q x = density annihilate q x := by
  have he : boxEmbed x.natAbs (densityAt q x x.natAbs) = densityOp q x :=
    (densityAt_localAt q x le_rfl).boxEmbed_eq le_rfl
  rw [← he]
  cases q <;> simp only [densityAt, dens, density, spinZ, charge, num, hop, map_smul,
    map_sub, map_add, map_mul, map_star, map_one, boxEmbed_site (mem_box_natAbs x)]

/-- The actual current-current observable of the open Hubbard boxes converges
along the whole sequence, for every fixed space and time separation. -/
theorem currentCorr_limit (x : ℤ) (t : ℝ) :
    Tendsto (fun n => Thermal.corr p.β t (Chain.H (2*n+1) p.U p.μ p.h)
      (currentAt q 0 n) (currentAt q x n)) atTop (𝓝 (currentCorr p q x t)) := by
  rw [currentCorr_omega]
  refine (((currentAt_local q 0).quasi.mul
    ((currentAt_local q x).quasi.act_real p t)).tendsto p).congr ?_
  intro n
  rw [finite, expect, H_full, Pi.mul_apply, act_evolve, Thermal.corr]

/-- Absolute summability through degree two justifies the two index shifts. -/
theorem quadratic_laplacian_sum {f : ℤ → ℝ} {a b c : ℝ}
    (h₀ : HasSum f a) (h₁ : HasSum (fun i : ℤ => (i:ℝ) * f i) b)
    (h₂ : HasSum (fun i : ℤ => (i:ℝ)^2 * f i) c) :
    HasSum (fun i : ℤ => (i:ℝ)^2 * (f (i-1) + f (i+1) - 2 * f i)) (2*a) := by
  have hL : HasSum (fun i : ℤ => (i:ℝ)^2 * f (i-1)) (c + 2*b + a) := by
    rw [← (Equiv.addRight (1:ℤ)).hasSum_iff]
    refine ((h₂.add (h₁.mul_left 2)).add h₀).congr_fun fun i => ?_
    change ((↑(i+1) : ℝ)^2 * f (i+1-1)) = _
    rw [add_sub_cancel_right]
    push_cast
    ring
  have hR : HasSum (fun i : ℤ => (i:ℝ)^2 * f (i+1)) (c - 2*b + a) := by
    rw [← (Equiv.addRight (-1:ℤ)).hasSum_iff]
    refine ((h₂.sub (h₁.mul_left 2)).add h₀).congr_fun fun i => ?_
    change ((↑(i + -1) : ℝ)^2 * f (i + -1 + 1)) = _
    rw [show i + -1 + 1 = i by omega]
    push_cast
    ring
  rw [show 2*a = c + 2*b + a + (c - 2*b + a) - 2*c by ring]
  exact ((hL.add hR).sub (h₂.mul_left 2)).congr_fun fun i => by ring

private theorem odd_sum_zero {f : ℤ → ℝ} {a : ℝ} (h : HasSum f a)
    (ho : ∀ i, f (-i) = -f i) : a = 0 := by
  have he : a = -a := ((Equiv.neg ℤ).hasSum_iff.mpr h).unique
    (h.neg.congr_fun fun i => ho i)
  linarith

private theorem quadratic_laplacian_sum' {f : ℤ → ℝ} {a : ℝ}
    (h₀ : HasSum f a) (h₁ : Summable (fun i : ℤ => (i:ℝ)^1 * f i))
    (h₂ : Summable (fun i : ℤ => (i:ℝ)^2 * f i)) :
    HasSum (fun i : ℤ => (i:ℝ)^2 * (f (i-1) + f (i+1) - 2 * f i)) (2*a) := by
  simp only [pow_one] at h₁
  exact quadratic_laplacian_sum h₀ h₁.hasSum h₂.hasSum

theorem current_laplacian_sum (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℝ)^2 *
      (dbl (fun s => (currentCorr p q (x-1) s).re) t +
        dbl (fun s => (currentCorr p q (x+1) s).re) t -
        2 * dbl (fun s => (currentCorr p q x s).re) t))
      (2 * dbl (totalCorr p q) t) := by
  exact quadratic_laplacian_sum' (f := fun x : ℤ => dbl (fun s => (currentCorr p q x s).re) t)
    (hasSum_dbl_totalCorr p q t) (summable_pow_dbl_currentCorr p q 1 t)
    (summable_sq_dbl_currentCorr p q t)

theorem weighted_slope_sum (t : ℝ) :
    HasSum (fun x : ℤ => (x:ℝ)^2 * (t * deriv (fun s => (lineCorr p q x s).re) 0))
      (tD (lineDiffusion p q) t - 2 * dbl (totalCorr p q) t) := by
  refine ((moment_sum p q t).sub (current_laplacian_sum p q t)).congr_fun fun i => ?_
  rw [lineCorr_dbl_eq]
  ring

/-- Green–Kubo for the constructed infinite-chain diffusion coefficient. -/
theorem line_green_kubo (t : ℝ) :
    tD (lineDiffusion p q) t = 2 * dbl (totalCorr p q) t := by
  refine sub_eq_zero.mp (odd_sum_zero (weighted_slope_sum p q t) ?_)
  intro x
  rw [lineCorr_re_deriv_odd, Int.cast_neg]
  ring

end Hubbard.Line

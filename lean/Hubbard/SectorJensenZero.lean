module

public import Hubbard.SectorJensenQuasi
public import Hubbard.SectorWeightCut

/-! # The zero-longitudinal-spin and zero-longitudinal-charge ensembles -/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Sector
open Line Fock Thermal

variable (p : Model) (s q : Bool)

theorem zero_admissible (hβ : 0 ≤ p.β) (hh : s = true → p.h = 0)
    (hμ : q = true → p.μ = 0) :
    Admissible p (fun n => zeroProjection s q (2*n)) := by
  refine ⟨_,Real.exp_pos (-(8*p.β)),?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let hn' : NeZero n := ⟨by omega⟩
  exact ⟨hn',zeroProjection_isSector s q p _,flip_sector s q _,
    zeroProjection_lower s q p hβ hh hμ (even_two_mul n)⟩

/-- Conditioning either or both longitudinal totals on zero preserves
the thermodynamic limit of every fixed local CAR observable. Only the
fields conjugate to the selected totals must vanish. -/
theorem zeroMean_limit {X : Family} (hβ : 0 ≤ p.β) (hh : s = true → p.h = 0)
    (hμ : q = true → p.μ = 0) (hx : Local X) :
    Tendsto (zeroMean p s q X) atTop (𝓝 (state p (ofQuasi hx.quasi))) :=
  (zero_admissible p s q hβ hh hμ).local_limit hx

def selected (s q : Bool) : Channel → Bool
  | .spin => s
  | .charge => q

theorem fixed_total {L : ℕ} (j : Channel) (hj : selected s q j = true) :
    zeroProjection s q L * total true j annihilator = 0 := by
  have ht : total true j (annihilator (L := L)) =
      Matrix.diagonal (fun t => (value true j id t : ℂ)) := total_diag true j id
  rw [zeroProjection,projection_physical,ht,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1
  funext t
  split
  · rename_i h
    have hz : value true j id t = 0 := by
      cases j
      · have hs : s = true := hj
        subst s
        exact congrArg Prod.fst h
      · have hq : q = true := hj
        subst q
        exact congrArg Prod.snd h
    simp [hz]
  · simp

/-- The measured total has variance zero at every finite length. The
unrestricted susceptibility therefore uses the local limit first. -/
theorem fixed_total_variance (j : Channel) (hj : selected s q j = true) (L : ℕ) :
    let Z := total true j (annihilator (L := L))
    let P := zeroProjection s q L
    conditioned p P (Z*Z) - (conditioned p P Z)^2 = 0 := by
  dsimp only
  have h := fixed_total (L := L) s q j hj
  have hz := congrArg (· * total true j (annihilator (L := L))) h
  rw [mul_assoc,zero_mul] at hz
  simp only [conditioned,expect,hz,h,gibbs,mul_zero,Matrix.trace_zero,zero_div,
    zero_pow (by decide : 2 ≠ 0),sub_zero]

end Hubbard.Sector

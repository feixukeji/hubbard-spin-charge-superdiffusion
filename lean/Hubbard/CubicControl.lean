module

public import Hubbard.CubicChildren
public import Hubbard.CubicErrorScale
public import Hubbard.CubicNodeErrors

/-!
# The cubic iteration on the infinite Hubbard chain

All scale thresholds are chosen before the active word. The only
restrictions on the Hamiltonian are zero spin field and nonzero coupling.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line

/-- Scale-dependent decompositions of the actual total current. -/
def CubicControl (p : Model) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ R : ℝ in atTop, Nonempty (CubicSteps (yangianFlow p) R κ C)

namespace Cubic

variable {p : Model} {C A ρ R δ ℓ u : ℝ} {K : ℕ} {ε : ℝ}

def errorCost (p : Model) (A ρ δ : ℝ) :=
  pairRecoveryCost p ρ δ + discardedScaleCost p A ρ δ + taylorScaleCost p A ρ δ +
    restoreCost p + pairScaleCost p A ρ δ

theorem Node.error_bound (x : Node R ρ) (hh : p.h = 0)
    (hr : PhysicalScale p 10 (1/4) R) (hs : FarScale p 1 R)
    (hρ : 0 < ρ) (hδ : 0 < δ) (ha : ShapeCost A)
    (hR : 1 ≤ R) (hact : R^(1/2:ℝ) < x.d) (hσ : 1 ≤ ρ*x.d)
    (w : WidthBounds δ x.d R ℓ u) :
    ‖stepError hh R ℓ u x.f x.b x.a‖ ≤ errorCost p A ρ δ * R^(-1/8:ℝ) * x.M := by
  have hu := (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 1/4)).trans w.retained
  have hm := x.coeff.nonneg
  have h₁ := x.pairError_bound hr gevreyCutoff_cutoff hρ hδ hR hact w.one w.upper w.lower
  have h₂ := (x.discarded_bound hh hr hρ ha w.one w.upper hu).trans
    (w.discarded_scale p ha hρ hδ hR hact hm)
  have h₃ := (x.taylor_bound hh hr hρ ha w.one w.upper u).trans
    (w.taylor_scale p ha hρ hδ hR hact hm)
  have h₄ := x.restore_bound hh hs hσ w.one w.upper w.retained
  have h₅ := (x.pairTerms_bound hh hr hρ ha w.one w.upper).trans
    (w.pairTerms_scale p ha hρ hδ hR hact hm)
  refine (stepError_norm hh R ℓ u x.f x.b x.a).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq ?_)
  simp only [errorCost,add_mul]

theorem steps_eventually (hh : p.h = 0) (hu : p.U ≠ 0) (h : KernelMass ρ C)
    (ha : ShapeCost A) (P : GainParameters (gainCost p C ρ)) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Node R ρ, R^(1/2:ℝ) < x.d →
      ActiveStep p P (max (primitiveCost p) (errorCost p A ρ (fraction P.K P.ε))) x := by
  filter_upwards [physicalScale p hh (show (0:ℝ) < 10 by norm_num)
    (show (0:ℝ) < 1/4 by norm_num), farScale_eventually p 1,
    eventually_activeScale P.K P.eps_pos P.eps_small h.1] with R hr hs hw x hx
  refine hw.activeStep h P hh hu x hx ?_ ?_
  · intro j hj
    have w := hw.width_bounds x hx hj
    exact (x.primitive_bound hh hr gevreyCutoff_cutoff w.one w.upper).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) x.geo.pos.le) x.coeff.nonneg)
  · intro j hj
    exact (x.error_bound hh hr hs h.1 (fraction_pos P.K P.eps_pos) ha hw.one hx
      (hw.radius x hx) (hw.width_bounds x hx hj)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg x.scale_pos.le _)) x.coeff.nonneg)

end Cubic

open Cubic

/-- No one-step estimates or thermodynamic hypotheses are inputs. -/
theorem cubic_control (p : Model) (hh : p.h = 0) (hu : p.U ≠ 0) : CubicControl p := by
  obtain ⟨ρ,C,h⟩ := exists_kernelMass
  obtain ⟨A,ha⟩ := shapeCost_exists
  obtain ⟨P⟩ := gainParameters_nonempty (gainCost_pos p h)
  exact control_of_activeSteps P hh (gainCost_pos p h).le h.1 (steps_eventually hh hu h ha P)

end Hubbard.Line

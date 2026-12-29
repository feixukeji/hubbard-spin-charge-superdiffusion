module

public import Hubbard.AuxEndpoint
public import Hubbard.AuxConvolution

/-! # Cancellation of the marked interval insertion in degrees zero to three -/

@[expose] public section
noncomputable section
namespace Hubbard.AuxConvolution
open AuxEndpoint AuxEnds AuxRebuild AuxSplit

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {L : ℕ} (c : Fin L → Spin → A) (U μ : ℝ)

def internal : Series (Mat A) := fun l r k =>
  matrixDeriv (ham c U μ l r) (rebuild c U (Finset.range L) l r k)

/-- Formula (residual) using the open-chain Hamiltonian on each interval. -/
def residual : Series (Mat A) :=
  corrected c U (Finset.range L) (internal c U μ) (left c U) (right c U)

variable {c U} {l r k : ℕ}

theorem residual_zero (hc : CAR c) (hu : U ≠ 0) (hl : l ≤ r) (hr : r ≤ L) (hk : k ≤ 3) :
    residual c U μ l r k = 0 := by
  rw [residual,corrected_eq _ _ _ _ _ _ hl hk]
  refine sandwich_zero _ _ _ hk ?_
  intro a b _ hab hb i hi
  simp only [Pi.sub_apply,internal,product,ends hc hu μ hab (hb.trans hr) hi]
  abel

end Hubbard.AuxConvolution

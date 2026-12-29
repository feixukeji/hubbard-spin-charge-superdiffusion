module

public import Hubbard.SectorWeightSupport
public import Hubbard.SectorJensenCasimir

/-!
# Positive total spin and eta-spin sectors on a physical even ring

A spectral projection removes the kernel of the Casimir. Its product
with the complementary zero projection includes the entire subspace of
longitudinal total one and complementary total zero.
-/

@[expose] public section
noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Fock Line Thermal

variable {L : ℕ} (j : Channel)

def positiveProjection (j : Channel) (L : ℕ) : Chain.Space L :=
  support (casimir j L) (casimir_self j L) * complement j L

theorem complement_support (L : ℕ) :
    Commute (complement j L) (support (casimir j L) (casimir_self j L)) := by
  apply support_comm
  apply Commute.symm
  cases j <;> exact casimir_zeroProjection _ _ _ _

theorem positiveProjection_self (L : ℕ) :
    star (positiveProjection j L) = positiveProjection j L := by
  rw [positiveProjection, star_mul, support_self, complement_self, (complement_support j L).eq]

theorem positiveProjection_sq (L : ℕ) :
    positiveProjection j L * positiveProjection j L = positiveProjection j L := by
  rw [positiveProjection, ← mul_assoc, mul_assoc _ (complement j L),
    (complement_support j L).eq, ← mul_assoc, support_sq, mul_assoc, complement_sq]

theorem positiveProjection_comm (p : Model) (hL : Even L) :
    Commute (ringH p L) (positiveProjection j L) := by
  apply (support_comm (casimir_self j L) (casimir_comm j p hL)).mul_right
  cases j <;> exact zeroProjection_comm _ _ _ _

theorem positiveProjection_map (Φ : Chain.Space L ≃⋆ₐ[ℂ] Chain.Space L)
    (h : Φ (casimir j L) = casimir j L)
    (hc : ∀ s q, Φ (zeroProjection s q L) = zeroProjection s q L) :
    Φ (positiveProjection j L) = positiveProjection j L := by
  rw [positiveProjection, map_mul, support_map _ _ h]
  cases j <;> rw [complement, hc]

theorem support_polarized (L : ℕ) :
    support (casimir j L) (casimir_self j L) * polarized j L = polarized j L := by
  have ht := support_of_square_le (casimir_self j L) (casimir_ge j L)
  have ht' := congrArg star ht
  rw [star_mul, support_self, total_self] at ht'
  have he := congrArg (fun X => X * polarized j L) ht'
  rw [mul_assoc, total_polarized, mul_smul_comm] at he
  exact (smul_right_injective (Chain.Space L) (by norm_num : (2 : ℂ) ≠ 0)) he

theorem polarized_le_positive (L : ℕ) : polarized j L ≤ positiveProjection j L :=
  projection_le (polarized_self j L) (polarized_sq j L)
    (positiveProjection_self j L) (positiveProjection_sq j L)
    (by rw [positiveProjection, mul_assoc, complement_polarized, support_polarized])

end Hubbard.Sector

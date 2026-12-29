module

public import Hubbard.SectorJensenQuasi
public import Hubbard.SectorJensenSymmetry
public import Hubbard.SectorWeightLower

/-!
# Positive total spin or eta spin with complementary total zero

This conditions on the nonzero spectrum of the angular Casimir, including
states with zero magnetic quantum number. The lower bound comes from a
smaller polarized subspace, while the thermal functional is conditioned
on the entire indicated projection.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Sector
open Line

variable {L : ℕ} (j : Channel) (p : Model)

theorem positiveProjection_shift [NeZero L] (hL : Even L) (a : Fin L) :
    ringShift a (positiveProjection j L) = positiveProjection j L :=
  positiveProjection_map j (ringShift a) (casimir_shift j hL a)
    (fun s q => zeroProjection_shift s q a)

theorem flip_positiveProjection (L : ℕ) :
    flip L (positiveProjection j L) = positiveProjection j L :=
  positiveProjection_map j (flip L) (flip_casimir j L) (fun s q => flip_sector s q L)

theorem positiveProjection_isSector [NeZero L] (hL : Even L) :
    IsSector p (positiveProjection j L) :=
  ⟨⟨positiveProjection_self j L,positiveProjection_sq j L,positiveProjection_comm j p hL⟩,
    positiveProjection_shift j hL⟩

def positiveMean (j : Channel) (p : Model) (X : Family) (n : ℕ) :=
  conditioned p (positiveProjection j (2*n)) (evenRead (X n))

theorem positive_admissible (hβ : 0 ≤ p.β) (hh : p.h = 0) (hμ : p.μ = 0) :
    Admissible p (fun n => positiveProjection j (2*n)) := by
  refine ⟨_,positiveConstant_pos j p,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  let hn' : NeZero n := ⟨by omega⟩
  exact ⟨hn',positiveProjection_isSector j p (even_two_mul n),flip_positiveProjection j _,
    positiveProjection_lower j p hβ hh hμ (even_two_mul n) (by omega)⟩

/-- Both positive-spin preparations have the unrestricted local limit. -/
theorem positiveMean_limit {X : Family} (hβ : 0 ≤ p.β) (hh : p.h = 0)
    (hμ : p.μ = 0) (hx : Local X) :
    Tendsto (positiveMean j p X) atTop (𝓝 (state p (ofQuasi hx.quasi))) :=
  (positive_admissible j p hβ hh hμ).local_limit hx

end Hubbard.Sector

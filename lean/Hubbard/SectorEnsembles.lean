module

public import Hubbard.SectorJensenZero
public import Hubbard.SectorJensenPositive
public import Hubbard.SectorJensenDynamics

/-!
# Projected ensembles on even Hubbard rings

The probability bound is uniform in the local observables. The state and
complex-time correlations have the unrestricted infinite-volume limits,
while `fixed_total_variance` concerns a measured total at finite length.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Sector
open Line

theorem Admissible.weight_lower {p : Model} {P : (n : ℕ) → Chain.Space (2*n)}
    (hs : Admissible p P) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re := by
  obtain ⟨c,hc,hP⟩ := hs
  refine ⟨c,hc,?_⟩
  filter_upwards [hP] with n hn
  obtain ⟨_,_,_,hw⟩ := hn
  exact hw

/-- Fix any selection of the two longitudinal totals at zero, with the
conjugate field vanishing in each selected channel. -/
theorem zeroProjection_ensemble (p : Model) (hβ : 0 < p.β) (s q : Bool)
    (hh : s = true → p.h = 0) (hμ : q = true → p.μ = 0) :
    let P := fun n : ℕ => zeroProjection s q (2*n)
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re) ∧
    (∀ {X : Family} (hx : Local X),
      Tendsto (fun n => conditioned p (P n) (evenRead (X n))) atTop
        (𝓝 (state p (ofQuasi hx.quasi)))) ∧
    (∀ {X Y : Family}, Local X → Local Y →
      TendstoLocallyUniformly (sectorCorrelation p P X Y) (Line.correlation p X Y) atTop) := by
  have hs := zero_admissible p s q hβ.le hh hμ
  exact ⟨hs.weight_lower,fun hx => hs.local_limit hx,fun hx hy => hs.correlation_limit hx hy⟩

/-- Select positive total spin or eta spin with the complementary
longitudinal total fixed at zero, at vanishing fields. -/
theorem positiveProjection_ensemble (p : Model) (hβ : 0 < p.β) (j : Channel)
    (hh : p.h = 0) (hμ : p.μ = 0) :
    let P := fun n : ℕ => positiveProjection j (2*n)
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re) ∧
    (∀ {X : Family} (hx : Local X),
      Tendsto (fun n => conditioned p (P n) (evenRead (X n))) atTop
        (𝓝 (state p (ofQuasi hx.quasi)))) ∧
    (∀ {X Y : Family}, Local X → Local Y →
      TendstoLocallyUniformly (sectorCorrelation p P X Y) (Line.correlation p X Y) atTop) := by
  have hs := positive_admissible j p hβ.le hh hμ
  exact ⟨hs.weight_lower,fun hx => hs.local_limit hx,fun hx hy => hs.correlation_limit hx hy⟩

end Hubbard.Sector

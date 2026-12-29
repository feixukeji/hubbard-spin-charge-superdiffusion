module

public import Hubbard.Thermal
public import Hubbard.Motion

/-!
# Passing spin–charge duality through the order of limits in (1.2)

For a fixed displacement first take open boxes [-n,n] to the line.
The spatial sum is imposed on the limiting correlations only. The existence
of the spin profile is a hypothesis, and transfers to the charge channel.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard

open Chain Thermal Fock

/-- Zero outside the box. For fixed x the cutoff is eventually inactive. -/
def localCorr (q : Channel) (β U μ h : ℝ) (x : ℤ) (t : ℝ) (n : ℕ) : ℂ :=
  if hx : -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) then
    let z : Fin (2*n+1) := ⟨n, by omega⟩
    let y : Fin (2*n+1) := ⟨(x + n).toNat, by omega⟩
    corr β t (H (2*n+1) U μ h) (density annihilator q z) (density annihilator q y)
  else 0

theorem localCorr_shiba (β U μ h : ℝ) (x : ℤ) (t : ℝ) :
    localCorr .spin β U μ h x t = localCorr .charge β (-U) h μ x t := by
  funext n
  unfold localCorr
  split
  · exact corr_shiba _ _ _ _ _ _ _
  · rfl

/-- A specification of the infinite-chain function D. The `HasSum` clause
requires convergence, even though Lean also gives a value to divergent tsums. -/
def HasProfile (q : Channel) (β U μ h : ℝ) (D : ℝ → ℝ) : Prop :=
  D 0 = 0 ∧ ∃ C : ℤ → ℝ → ℂ,
    (∀ x t, Tendsto (localCorr q β U μ h x t) atTop (𝓝 (C x t))) ∧
    ∀ t, HasSum (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) (tD D t)

variable {q : Channel} {β U μ h : ℝ} {D D' : ℝ → ℝ}

theorem HasProfile.unique (hd : HasProfile q β U μ h D) (hd' : HasProfile q β U μ h D') :
    D = D' := by
  obtain ⟨h0, C, hc, he⟩ := hd
  obtain ⟨h0', C', hc', he'⟩ := hd'
  have eq : C = C' := funext fun x => funext fun t => tendsto_nhds_unique (hc x t) (hc' x t)
  subst C'
  funext t
  by_cases ht : t = 0
  · simp [ht, h0, h0']
  · exact mul_left_cancel₀ ht ((he t).unique (he' t))

theorem profile_shiba :
    HasProfile .spin β U μ h D ↔ HasProfile .charge β (-U) h μ D := by
  simp only [HasProfile, localCorr_shiba]

/-- The charge profile at half filling is the spin profile at zero field,
with the sign of U reversed. -/
theorem spin_charge_eq (hs : HasProfile .spin β (-U) h 0 D)
    (hc : HasProfile .charge β U 0 h D') : D = D' := by
  have hs' := profile_shiba.mp hs
  rw [neg_neg] at hs'
  exact hs'.unique hc

end Hubbard

module

public import Hubbard.OverlapObservable

/-!
# The two-channel statement of the overlap

For charge the current in the Gibbs trace is the physical charge current.
Only the test density is constructed by applying the staggered particle-hole
map to the spin test at the dual parameters.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line.Overlap
open Fock

theorem current_onBox (x : ℤ) :
    ∀ᶠ n in atTop, Shiba.onBox n (currentAt .spin x n) = currentAt .charge x n := by
  filter_upwards [eventually_ge_atTop (x.natAbs+1)] with n hn
  have h : Shiba.colour n (site n x) ≠ Shiba.colour n (site n (x+1)) := by
    rw [Shiba.colour,Shiba.colour,pos_site (mem_box.mpr (by omega)),pos_site (mem_box.mpr (by omega))]
    exact lineParity_adjacent x
  simp only [currentAt,current,← Hubbard.current_shiba _ _ (car_chain _) h,
    spinCurrent,flux,hop,map_sub,map_smul,map_mul,map_star,Shiba.onBox_gen]

theorem products_shiba (p : Model) (θ : ℝ → ℝ) (R : ℝ) (x : ℤ) :
    products p.shiba .charge θ R x =ᶠ[atTop] products p .spin θ R x := by
  filter_upwards [current_onBox (-x)] with n hn
  simp only [products,testFor,spinSide,Model.shiba_shiba,finite,Pi.mul_apply,← hn,
    ← map_mul,Shiba.onBox_expect,boxDuhamel,Thermal.evolve_zero,← Shiba.onBox_H,Model.shiba_beta]
  exact congrArg (fun z : ℂ => (_,z.re))
    (Thermal.duhamel_invariant (Shiba.implementer n) _ _ _ _)

variable (p : Model) (q : Channel) (θ : ℝ → ℝ) (R : ℝ)

theorem products_limit (hβ : 0 < p.β) (x : ℤ) :
    ∃ l, Tendsto (products p q θ R x) atTop (𝓝 l) := by
  have h (m : Model) (hb : 0 < m.β) : ∃ l, Tendsto (products m .spin θ R x) atTop (𝓝 l) := by
    let hy := test_local m (weights θ R) ⌈R⌉₊
    exact ⟨_,(((currentAt_local .spin (-x)).mul hy).tendsto m).prodMk_nhds
      (localDuhamel_limit m .spin hb hy x 0)⟩
  cases q with
  | spin => exact h p hβ
  | charge =>
    obtain ⟨l,hl⟩ := h p.shiba hβ
    exact ⟨l,hl.congr' (by simpa only [Model.shiba_shiba] using
      (products_shiba p.shiba θ R x).symm)⟩

theorem products_sum (hb : 0 < p.β) :
    HasSum (fun x => limUnder atTop (products p q θ R x))
      (ordinary (spinSide p q) θ R,duhamel (spinSide p q) θ R) := by
  have h (m : Model) (hβ : 0 < m.β) :
      HasSum (fun x => limUnder atTop (products m .spin θ R x))
        (ordinary m θ R,duhamel m θ R) := by
    let hy := test_local m (weights θ R) ⌈R⌉₊
    have h₁ := (currentAt_local .spin 0).summable_chainCov_orbit m hy 0
    have h₂ := hasSum_boxDuhamel m .spin hβ hy 0
    have he : ordinary m θ R = sumOrbit m (currentAt_local .spin 0) hy 0 := by
      have H := pairing_real m (weights θ R) ⌈R⌉₊ 0
      rw [Complex.ofReal_zero,modeFlow_zero] at H
      exact H.symm
    rw [he,duhamel,h₂.tsum_eq]
    refine (h₁.hasSum.prodMk h₂).congr_fun fun x => ?_
    obtain ⟨z,hz⟩ := products_limit m .spin θ R hβ x
    rw [hz.limUnder_eq]
    refine Prod.ext ?_ ?_
    · have hx := ((currentAt_local .spin (-x)).mul hy).tendsto m
      have h₀ : z.1 = omega m (currentAt .spin (-x) * test m (weights θ R) ⌈R⌉₊) :=
        tendsto_nhds_unique ((continuous_fst.tendsto z).comp hz) hx
      rw [h₀]
      have hh := congrFun (correlation_current_local m .spin hy x) 0
      simpa only [Line.correlation,mul_zero,act_zero,localPairOrbit] using hh
    · exact ((continuous_snd.tendsto z).comp hz).limUnder_eq.symm
  cases q with
  | spin => exact h p hb
  | charge =>
    refine (h p.shiba hb).congr_fun fun x => ?_
    obtain ⟨z,hz⟩ := products_limit p .charge θ R hb x
    have he : products p .charge θ R x =ᶠ[atTop] products p.shiba .spin θ R x := by
      simpa only [Model.shiba_shiba] using products_shiba p.shiba θ R x
    exact hz.limUnder_eq.trans (hz.congr' he).limUnder_eq.symm

theorem thermal_overlap (hb : 0 < p.β) (hu : p.U ≠ 0)
    (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0)
    (hc : Continuous θ) (ho : ∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1)
    (hz : ∀ x : ℝ, 2 ≤ x → θ x = 0) :
    let m := spinSide p q
    ∃ b : ℝ, Tendsto (edgeResponse m) atTop (𝓝 (halfResponse m)) ∧
      (b:ℂ) = 2 / (m.U:ℂ) * halfResponse m ∧
      Real.exp (-2*m.β) / (2 * |m.U| * (1 + Real.exp (-m.β*m.U/2) * Real.cosh (m.β*m.μ))) ≤
        Real.sign m.U * b ∧
      Tendsto (fun r => ∑' x, limUnder atTop (products p q θ r x)) atTop (𝓝 ((b:ℂ),b)) := by
  have hm : 0 < (spinSide p q).β := by cases q <;> exact hb
  have hh : (spinSide p q).h = 0 := by cases q <;> exact hf
  have hU : (spinSide p q).U ≠ 0 := by
    cases q
    · exact hu
    · exact neg_ne_zero.mpr hu
  obtain ⟨b,h₁,h₂,h₃,h₄⟩ := overlap _ hm hh hU
  obtain ⟨h,_,k⟩ := h₄ θ hc ho hz
  exact ⟨b,h₁,h₂,h₃,(h.prodMk_nhds k).congr fun r => (products_sum p q θ r hb).tsum_eq.symm⟩

end Hubbard.Line.Overlap

module

public import Hubbard.LineCore
public import Hubbard.Profile
public import Hubbard.OverlapObservable
public import Hubbard.LineBandProduct
public import Hubbard.LineMomentumLipschitz
public import Hubbard.LineYangianCutoff
public import Hubbard.LineManyMixedRow
public import Hubbard.LineTriangular
public import Hubbard.SectorJensenDynamics
public import Hubbard.SectorWeightCasimir
public import Hubbard.AuxPhysical
public import Hubbard.TraceCurve
public import Hubbard.TraceResponse
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hubbard transport: observables and statements

`Line.Model` has four real coordinates `β, U, μ, h`, in that order. The
annihilators are Fock matrices. `Chain.H` sums the hopping, interaction
and field terms over the open chain. `Thermal.corr β t H X Y` is
`Tr(exp(-βH) X exp(itH) Y exp(-itH)) / Tr(exp(-βH))`.
Both spatial sums below use limits at fixed displacement and time.
Existence of the limits, sums and unique spectral measure is a conclusion.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace Hubbard.Paper
open Line

variable (p : Model) (q : Channel)

def OnAxis : Prop := match q with
  | .spin => p.h = 0
  | .charge => p.μ = 0

def Hamiltonian (L : ℕ) := Chain.H L p.U p.μ p.h

def finiteDensity (x : ℤ) (t : ℝ) := localCorr q p.β p.U p.μ p.h x t

def finiteCurrent (x : ℤ) (t : ℝ) (n : ℕ) :=
  let j := fun y : ℤ => current Fock.annihilator q (site n y) (site n (y+1))
  Thermal.corr p.β t (Hamiltonian p (2*n+1)) (j 0) (j x)

def C (x : ℤ) (t : ℝ) := limUnder atTop (finiteDensity p q x t)
def JJ (x : ℤ) (t : ℝ) := limUnder atTop (finiteCurrent p q x t)
def CJ (t : ℝ) := ∑' x : ℤ, (JJ p q x t).re

def E (t : ℝ) := ∑' x : ℤ, (x:ℝ)^2 * (C p q x t - C p q x 0).re
def D (t : ℝ) := E p q t / t
def χ := (∑' x : ℤ, C p q x 0).re
def χth (a : ℝ) := p.β * a^2 * χ p q
def Emax (T : ℝ) := sSup (E p q '' Set.Icc 0 T)
def Dmax (T : ℝ) := sSup (D p q '' Set.Icc 0 T)
def exceptional (ε : ℝ) := {t : ℝ | 0 < t ∧ D p q t < t^ε}

def Spectrum (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν.map ((-1 : ℝ) * ·) = ν ∧
    ∀ t, CJ p q t = ∫ ω, Real.cos (t * ω) ∂ν

def ν : Measure ℝ := Classical.epsilon (Spectrum p q)

def g (β ω : ℝ) :=
  let x := β * ω / 2
  if x = 0 then 1 else Real.tanh x / x

def drude (a : ℝ) := p.β * a^2 / 2 * (ν p q).real {0}
def σreg (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.pi * p.β * a^2) •
    ((ν p q).withDensity (fun ω => ENNReal.ofReal (g p.β ω))).restrict ({0} : Set ℝ)ᶜ
def σ (a ε : ℝ) := (1 / Real.pi) * ∫ ω, ε / (ε^2 + ω^2) ∂σreg p q a
def einstein (a ε : ℝ) := σ p q a ε / χth p q a

def Limits : Prop :=
  (∀ x t, Tendsto (finiteDensity p q x t) atTop (𝓝 (C p q x t))) ∧
  (∀ x t, Tendsto (finiteCurrent p q x t) atTop (𝓝 (JJ p q x t))) ∧
  (∀ t, HasSum (fun x : ℤ => (x:ℝ)^2 * (C p q x t - C p q x 0).re) (E p q t)) ∧
  (∀ t, HasSum (fun x : ℤ => C p q x t) (χ p q : ℂ)) ∧
  (∀ t, HasSum (fun x : ℤ => (JJ p q x t).re) (CJ p q t)) ∧
  (∃! μ, Spectrum p q μ) ∧ Spectrum p q (ν p q) ∧
  0 < χ p q ∧ D p q 0 = 0 ∧ ∀ t, E p q t = t * D p q t

def Averages : Prop :=
  (∃ c > (0:ℝ), ∀ᶠ T in atTop,
    c * T^(6/5:ℝ) ≤ 1/T * (∫ t in (0:ℝ)..T, E p q t) ∧
    1/T * (∫ t in (0:ℝ)..T, E p q t) ≤ Emax p q T ∧
    c * T^(1/4:ℝ) ≤ Dmax p q T ∧
    c * T^(1/5:ℝ) ≤ 1/T * (∫ t in T..(2*T), D p q t)) ∧
  ((2 - Real.sqrt 3 : ℝ) : EReal) ≤
    limsup (fun t : ℝ => ((Real.log (D p q t) / Real.log t : ℝ) : EReal)) atTop

def Sparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/5 → ∃ K > (0:ℝ), ∀ᶠ T in atTop,
    volume (exceptional p q ε ∩ Set.Ioc 0 T) ≤ ENNReal.ofReal (K * T^(3/4 + 5/4 * ε))

def Response : Prop :=
  ν p q {0} = 0 ∧ ∀ a : ℝ, a ≠ 0 →
    drude p q a = 0 ∧ 0 < χth p q a ∧
    (∃ c > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), c * ε^(-(1/5:ℝ)) ≤ σ p q a ε) ∧
    Tendsto (einstein p q a) (𝓝[>] (0:ℝ)) atTop

def Point : Prop :=
  ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ T in atTop,
    c * T * Real.log (Real.log (Real.log T)) ≤ E p q T ∧ E p q T ≤ K * T^(2-γ)

/-- The bounds with a common lower constant and a common time threshold. -/
def JointBounds : Prop :=
  ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ T in atTop,
    c * T * Real.log (Real.log (Real.log T)) ≤ E p q T ∧ E p q T ≤ K * T^(2-γ) ∧
    c * T^(6/5:ℝ) ≤ 1/T * (∫ t in (0:ℝ)..T, E p q t) ∧
    1/T * (∫ t in (0:ℝ)..T, E p q t) ≤ Emax p q T ∧
    c * T^(1/4:ℝ) ≤ Dmax p q T ∧
    c * T^(1/5:ℝ) ≤ 1/T * (∫ t in T..(2*T), D p q t)

/-- Theorem 1.1, with the response for every nonzero choice of units. -/
def Theorem11 : Prop :=
  Limits p q ∧ JointBounds p q ∧
  ((2 - Real.sqrt 3 : ℝ) : EReal) ≤
    limsup (fun t : ℝ => ((Real.log (D p q t) / Real.log t : ℝ) : EReal)) atTop ∧
  Sparse p q ∧ Response p q ∧
  Tendsto (fun t => D p q t / (2 * χ p q)) atTop atTop

/-- Proposition 4.3. Each threshold may depend on the fixed exponents. -/
def Gaps : Prop :=
  (∀ ε δ : ℝ, 0 < ε → ε < 1/5 → 0 < δ →
    ∀ᶠ T in atTop, ∀ a b : ℝ, 0 ≤ a → b ≤ 2*T →
      T^(3/4 + 5/4 * ε + 2*δ) ≤ b-a → ∃ t, a < t ∧ t < b ∧ 0 < t ∧ t^ε ≤ D p q t) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1/5 → ∃ c > (0:ℝ), ∀ᶠ S in atTop, S ∈ exceptional p q ε →
    c * S^(1/2 - ε) ≤ Dmax p q S ∧ c * S^(3/2 * (1-ε)) ≤ Emax p q S) ∧
  (∀ ε δ : ℝ, 0 < ε → ε < 1/20 → 0 < δ → δ < 1/100 →
    ∀ᶠ S in atTop, S ∈ exceptional p q ε →
      ∀ t, S^(4/3 + 2*ε + 2*δ) ≤ t → t ≤ S^(2 - 8*ε - 5*δ) → t^ε ≤ D p q t) ∧
  (∀ ε δ : ℝ, 0 < ε → ε < 1/25 → 0 < δ → δ < 1/100 →
    ∀ᶠ X in atTop, ∃ Y, X ≤ Y ∧ Y ≤ X^(2 + 3*ε + 3*δ) ∧
      ∀ t, Y ≤ t → t ≤ Y^(3/2 - 9*ε - 6*δ) → t^ε ≤ D p q t) ∧
  (∀ a θ : ℝ, 1/5 ≤ a → a < 2 - Real.sqrt 3 → 1/(1-2*a) < θ →
    ∀ᶠ X in atTop, ∃ t, X ≤ t ∧ t ≤ X^θ ∧ t^a ≤ D p q t ∧
      t^a / 64 ≤ 1/t * ∫ s in t..(2*t), D p q s)

/-! ## Overlap and separated correlations -/

open Line.Overlap

def ThermalOverlap : Prop :=
  let m := spinSide p q
  ∃ b : ℝ, Tendsto (edgeResponse m) atTop (𝓝 (halfResponse m)) ∧
    (b:ℂ) = 2 / (m.U:ℂ) * halfResponse m ∧
    Real.exp (-2*m.β) / (2 * |m.U| * (1 + Real.exp (-m.β*m.U/2) * Real.cosh (m.β*m.μ))) ≤
      Real.sign m.U * b ∧
    ∀ θ : ℝ → ℝ, Continuous θ → (∀ x ∈ Set.Icc (0:ℝ) 1, θ x = 1) →
      (∀ x : ℝ, 2 ≤ x → θ x = 0) →
      let J := fun r => ∑' x, limUnder atTop (products p q θ r x)
      Tendsto J atTop (𝓝 ((b:ℂ),b)) ∧ Tendsto (fun r => (J r).1.re) atTop (𝓝 b)

def Momentum : Prop :=
  ∃ K > (0:ℝ), ∀ a : Axis, ∀ T : ℝ, 1 ≤ T → ∀ u ∈ Set.Icc 0 T, ∀ k : ℝ,
    momentumNorm p k (∫ s in (0:ℝ)..u, flow p s (currentAxis a 0)) ≤
      K * (1 + T * |k|) * GNS.W p .spin T

inductive EndPoint where
  | spin (a : Axis)
  | current (a : Axis)
  | primitive (a : Axis)

def EndPoint.eval (p : Model) (t : ℝ) : EndPoint → ChainAlg
  | .spin a => flow p t (spinAxis a 0)
  | .current a => flow p t (currentAxis a 0)
  | .primitive a => ∫ s in (0:ℝ)..t, flow p s (currentAxis a 0)

def factorError (t : ℝ) (S : Finset ℤ) (v : ℤ → ℂ) (x y : EndPoint) : ℝ :=
  let A := x.eval p t
  let B := y.eval p t
  |momentumNorm p 0 (bandProduct S v A B)^2 -
    bandRealIntegral (fun k => ‖bandPolynomial S v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2)|

def FourPoint : Prop :=
  ∃ η > (0:ℝ), ∃ c > (0:ℝ), ∀ B : ℝ, 0 ≤ B → ∀ᶠ R : ℕ in atTop,
    ∀ t : ℝ, |t| ≤ η * R →
    (∀ (S : Finset ℤ) (v : ℤ → ℂ), S.card ≤ 4*R →
      (∀ i ∈ S, ‖v i‖ ≤ B) → (∀ i ∈ S, R ≤ i.natAbs) →
      (∀ i ∈ S, ∀ j ∈ S, (0 ≤ i ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j ≤ 0)) →
      ∀ x y, factorError p t S v x y ≤ Real.exp (-c * R)) ∧
    ‖inner ℂ (lineCurrent p .spin 0) (modeFlow p 0 t (cutDY p R))‖ ≤
      bandMass p * 1040 * Real.exp (-c * R)

open Line.Many
universe u

/-- The tuple is anchored at a fixed index to take the quotient by translation. -/
def OrdinaryWords : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∀ᶠ R : ℝ in atTop,
    ∀ {l : ℕ} {ι : Type u} {s : Finset ι} {x : ι → Fin l → ℤ} {j : Fin l},
    (l:ℝ) ≤ K * Real.log R → Set.InjOn x s → (∀ b ∈ s, x b j = 0) →
    (∀ b ∈ s, ∀ i, ((x b i).natAbs:ℝ) ≤ K*R) →
    (∀ b ∈ s, ∀ i j, i < j → (x b i:ℝ) + c*R^(1/4:ℝ) ≤ x b j) →
    ∀ (a : Fin l → Axis) (j' : Option (Fin l)) (f : ι → ℂ) (k : ℝ),
      momentumNorm p k (∑ b ∈ s, f b • spinWord p a j' (x b))^2 ≤
        (currentCost p+1) * ∑ b ∈ s, ‖f b‖^2

/-- Internal positions of the consecutive group are retained in the coefficient array. -/
def MixedWords : Prop :=
  ∀ (w : ℕ) (M K c : ℝ), 1 ≤ M → 0 < K → 0 < c → ∀ᶠ R : ℝ in atTop,
    ∀ {m j : ℕ} {ι : Type u} {s : Finset ι}
      {x : ι → Fin j ⊕ Fin m → ℤ} {pivot : Fin j ⊕ Fin m}
      (a : Fin m → Axis) (j' : Option (Fin m)) (S : Fin j → Block p w M),
    (∀ i, (S i).c = 0) → 1 ≤ j → j ≤ 3 → (m:ℝ)+1 ≤ K*Real.log R →
    Set.InjOn x s → (∀ b ∈ s, x b pivot = 0) →
    (∀ b ∈ s, ∀ i, ((x b i).natAbs:ℝ) ≤ K*R) →
    (∀ b ∈ s, ∀ i k, i < k → (x b (.inr i):ℝ) + c*R^(1/4:ℝ) ≤ x b (.inr k)) →
    ∀ g : ℕ, g ≤ m →
    (∀ b ∈ s, ∀ i k, if i.val < g then
      (x b (.inr i):ℝ) + c*R^(1/4:ℝ) ≤ x b (.inl k)
      else (x b (.inl k):ℝ) + c*R^(1/4:ℝ) ≤ x b (.inr i)) →
    ∀ (f : ι → ℂ) (k : ℝ), momentumNorm p k (∑ b ∈ s, f b •
      (groupAt S (x b ∘ Sum.inl) * spinWord p a j' (x b ∘ Sum.inr)))^2 ≤
        (groupCost p w M * currentCost p+1) * ∑ b ∈ s, ‖f b‖^2

/-! ## The response and the projected ensembles -/

def TimeLimits : Prop :=
  Tendsto (D p q) atTop atTop ∧ Tendsto (triangularRatio p q) atTop atTop ∧
  (¬ ∃ l : ℝ, Tendsto (unweightedDuhamel p q) atTop (𝓝 l)) ∧
  Tendsto (fun T => 1/T * ∫ t in (0:ℝ)..T, CJ p q t) atTop (𝓝 0)

def Ensemble (P : (n : ℕ) → Chain.Space (2*n)) : Prop :=
  (∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re) ∧
  (∀ {X : Family} (hx : Local X), Tendsto (fun n =>
    Sector.conditioned p (P n) (evenRead (X n))) atTop (𝓝 (state p (ofQuasi hx.quasi)))) ∧
  ∀ {X Y : Family}, Local X → Local Y →
    TendstoLocallyUniformly (Sector.sectorCorrelation p P X Y) (Line.correlation p X Y) atTop

/-! ## The ring and Brownian tests -/

section Interval
open AuxPhysical AuxSplit

def Split {ι A : Type*} [LinearOrder ι] [Ring A] [Algebra ℂ A] [StarRing A]
    (c : ι → Spin → A) (U : ℝ) : Prop :=
  ∀ (I₁ I₂ : Finset ι) (B₁ B₂ : Finset (ι × ι)),
    (∀ x ∈ I₁, ∀ y ∈ I₂, x < y) →
    (∀ e ∈ B₁, e.1 ∈ I₁ ∧ e.2 ∈ I₁) → (∀ e ∈ B₂, e.1 ∈ I₂ ∧ e.2 ∈ I₂) →
    ∀ k : ℕ, k ≤ 3 →
      T (M c (I₁ ∪ I₂)) (Y c U (I₁ ∪ I₂) (B₁ ∪ B₂)) k =
      ∑ s ∈ Finset.range (k+1), T (M c I₁) (Y c U I₁ B₁) s * T (M c I₂) (Y c U I₂ B₂) (k-s)

end Interval

open TraceBrownian RingTest

def Moments (ι : Type u) : Prop :=
  ∃ C > (0:ℝ), ∀ (N : ℕ) (s : Finset ι) (z : ι → ℝ) (w : ι → List ℕ),
    RingSeries.admissible N s z w → ∀ n : ℕ, ∀ [NeZero n], momentCost C N ≤ ((2*n:ℕ):ℝ) →
      let A := RingSeries.test p s z w n
      let L := ((2*n:ℕ):ℝ)
      let P := TraceSystem.poly s z w
      let V := ∫ ω, TraceSystem.m ω ^ 2 * P 0 ω ^ 2 ∂prob
      let J := ordinaryEdge p / (2 * susceptibility p .spin) *
        ∫ ω, TraceSystem.m ω * deriv (fun t => P t ω) 0 ∂prob
      star A = A ∧
      ‖ringExpect p (A^2) - (V:ℂ)‖ ≤ momentCost C N * L^(-1/2:ℝ) ∧
      ‖ringExpect p (RingWindow.total .spin n * A) - (J:ℂ)‖ ≤ momentCost C N * L^(-1/2:ℝ) ∧
      ringNorm p (derivative p A) ≤ momentCost C N * L^(-3/2:ℝ)

def ClassicalTests : Prop :=
  Tendsto (fun r : ℝ => ∫ ω, TraceSystem.m ω * TraceSystem.f' r ω ∂prob) atTop (𝓝 (2/3)) ∧
  ∃ C > (0:ℝ), ∀ j k : ℕ, 1 ≤ j →
    let F := fun ω => ∑ i ∈ Finset.range k, TraceSystem.f (2^(j+i)) 0 ω
    MemLp F 4 prob ∧ lpNorm F 4 prob ≤ C * Real.sqrt k

def PolynomialApproximation : Prop :=
  ∃ C > (0:ℝ), ∀ r : ℝ, 2 ≤ r → ∃ (n l : ℕ) (z : Fin l → ℝ) (w : Fin l → List ℕ),
    let P := TraceSystem.poly Finset.univ z w
    let P' := fun ω => deriv (fun t => P t ω) 0
    (n:ℝ) ≤ Real.exp (C*r^2) ∧ RingSeries.admissible n Finset.univ z w ∧
    MemLp (P 0 - TraceSystem.f r 0) 4 prob ∧ MemLp (P' - TraceSystem.f' r) 2 prob ∧
    lpNorm (P 0 - TraceSystem.f r 0) 4 prob + lpNorm (P' - TraceSystem.f' r) 2 prob ≤ 1/r^2

end Hubbard.Paper

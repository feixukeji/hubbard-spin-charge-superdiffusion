module

public import Hubbard.Chain
public import Hubbard.FiniteOrbit
public import Hubbard.Current
public import Hubbard.LoopOverlap

/-!
# Microscopic current-test interfaces

This module separates the finite-chain identities from the quantitative
infinite-volume input used by `CurrentTests`.  The finite identities are
proved from the CAR algebra.  The passage to a common infinite-volume
trajectory is represented by an explicit witness, so no thermodynamic-limit
or loop-ensemble statement is hidden in an axiom.
-/

@[expose] public section
noncomputable section

namespace Hubbard

open Spin
open Fock
open scoped ComplexConjugate

/-- The local continuity equation on an open finite chain. -/
def ContinuityEquation (L : ℕ) (q : Channel) (U μ h : ℝ) : Prop :=
  ∀ z : Fin L,
    Complex.I • ⁅Chain.H L U μ h, density Fock.annihilator q z⁆ =
      ∑ e ∈ Chain.openBonds L,
        ((if e.2 = z then current Fock.annihilator q e.1 e.2 else 0) -
          (if e.1 = z then current Fock.annihilator q e.1 e.2 else 0))

/-- The finite-chain continuity equation is an algebraic theorem. -/
theorem chain_continuity_equation (L : ℕ) (q : Channel) (U μ h : ℝ) :
    ContinuityEquation L q U μ h := by
  intro z
  exact Chain.continuity q z U μ h

/-- Conservation of the total spin or charge on an open finite chain. -/
def ConservationEquation (L : ℕ) (q : Channel) (U μ h : ℝ) : Prop :=
  Complex.I • ⁅Chain.H L U μ h, ∑ z : Fin L, density Fock.annihilator q z⁆ = 0

theorem chain_conservation_equation (L : ℕ) (q : Channel) (U μ h : ℝ) :
    ConservationEquation L q U μ h := by
  simpa only [ConservationEquation] using Chain.total_conservation L q U μ h

/-- The open-boundary polarization identity `𝒟P = J`. -/
def BoundaryCurrentEquation (L : ℕ) (q : Channel) (U μ h : ℝ) : Prop :=
  Complex.I • ⁅Chain.H L U μ h, Chain.P L q⁆ = Chain.J L q

theorem chain_boundary_current (L : ℕ) (q : Channel) (U μ h : ℝ) :
    BoundaryCurrentEquation L q U μ h := by
  simpa only [BoundaryCurrentEquation] using Chain.polar_derivative L q U μ h

/-- The contact term obtained from the same finite-chain polarization. -/
def BoundaryContactEquation (L : ℕ) (q : Channel) : Prop :=
  ⁅Chain.P L q, Chain.J L q⁆ =
    (Complex.I / 4) • ∑ e ∈ Chain.openBonds L,
      bond Fock.annihilator e.1 e.2

theorem chain_boundary_contact (L : ℕ) (q : Channel) :
    BoundaryContactEquation L q := by
  simpa only [BoundaryContactEquation] using Chain.contact L q

/-- A loop witness records the alternating crossing geometry together with
its odd-cardinality condition.  The latter is the only combinatorial input
needed for the unit overlap lower bound. -/
structure LoopOverlapWitness where
  crossings : OrientedCrossings
  odd_count : Odd crossings.count

abbrev LoopOverlapWitness.overlap (w : LoopOverlapWitness) : ℚ :=
  signedOverlapMean w.crossings

theorem LoopOverlapWitness.overlap_nonneg (w : LoopOverlapWitness) :
    0 ≤ w.overlap := by
  exact signedOverlapMean_nonneg w.crossings

theorem LoopOverlapWitness.overlap_le_one (w : LoopOverlapWitness) :
    w.overlap ≤ 1 := by
  exact signedOverlapMean_le_one w.crossings

theorem LoopOverlapWitness.overlap_eq_one (w : LoopOverlapWitness) :
    w.overlap = 1 := by
  change signedOverlapMean w.crossings = 1
  rw [signedOverlapMean_eq_total, w.crossings.total]
  have hne : ¬ Even w.crossings.count := Nat.not_even_iff_odd.mpr w.odd_count
  simp [hne]

/-- A finite loop/path ensemble with a nonnegative normalized weight.  The
path field contains the oriented crossing data used by the loop argument. -/
structure FiniteLoopPathConfiguration (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  path : Ω → OrientedCrossings
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1

namespace FiniteLoopPathConfiguration

variable {Ω : Type*} [Fintype Ω]

/-- The probability mass assigned to a finite event. -/
def eventMass (c : FiniteLoopPathConfiguration Ω) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, c.weight ω

/-- The signed loop overlap attached to one path. -/
def pathOverlap (c : FiniteLoopPathConfiguration Ω) (ω : Ω) : ℝ :=
  (signedOverlapMean (c.path ω) : ℝ)

/-- The weighted loop overlap of the finite path ensemble. -/
def weightedOverlap (c : FiniteLoopPathConfiguration Ω) : ℝ :=
  ∑ ω, c.weight ω * c.pathOverlap ω

/-- Canonical one-path ensemble.  It is useful for reducing a deterministic
loop estimate to the finite weighted formulation. -/
def singleton (p : OrientedCrossings) :
    FiniteLoopPathConfiguration PUnit where
  weight := fun _ => 1
  path := fun _ => p
  weight_nonneg := by intro ω; norm_num
  normalized := by simp

@[simp] lemma singleton_eventMass_univ (p : OrientedCrossings) :
    (singleton p).eventMass (Finset.univ : Finset PUnit) = 1 := by
  simp [eventMass, singleton]

@[simp] lemma singleton_weightedOverlap (p : OrientedCrossings) :
    (singleton p).weightedOverlap = (signedOverlapMean p : ℝ) := by
  simp [weightedOverlap, pathOverlap, singleton]

lemma singleton_weightedOverlap_eq_one (p : OrientedCrossings)
    (hodd : Odd p.count) :
    (singleton p).weightedOverlap = 1 := by
  rw [singleton_weightedOverlap]
  have h := LoopOverlapWitness.overlap_eq_one
    ({ crossings := p, odd_count := hodd } : LoopOverlapWitness)
  exact_mod_cast h

lemma pathOverlap_nonneg (c : FiniteLoopPathConfiguration Ω) :
    ∀ ω, 0 ≤ c.pathOverlap ω := by
  intro ω
  change (0 : ℝ) ≤ (signedOverlapMean (c.path ω) : ℝ)
  exact_mod_cast signedOverlapMean_nonneg (c.path ω)

lemma eventMass_nonneg (c : FiniteLoopPathConfiguration Ω) (E : Finset Ω) :
    0 ≤ c.eventMass E := by
  simpa [eventMass] using (Finset.sum_nonneg fun ω hω => c.weight_nonneg ω)

lemma eventMass_le_one (c : FiniteLoopPathConfiguration Ω) (E : Finset Ω) :
    c.eventMass E ≤ 1 := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (s := E) (t := Finset.univ) (f := c.weight) (by simp)
    (fun ω _ hω => c.weight_nonneg ω)
  simpa [eventMass, c.normalized] using hs

lemma eventMass_pos_singleton (c : FiniteLoopPathConfiguration Ω) (ω : Ω)
    (hω : 0 < c.weight ω) :
    0 < c.eventMass ({ω} : Finset Ω) := by
  simpa [eventMass] using hω

lemma weightedOverlap_nonneg (c : FiniteLoopPathConfiguration Ω)
    (hpath : ∀ ω, 0 ≤ c.pathOverlap ω) :
    0 ≤ c.weightedOverlap := by
  exact Finset.sum_nonneg fun ω hω =>
    mul_nonneg (c.weight_nonneg ω) (hpath ω)

lemma weightedOverlap_lower_of_event (c : FiniteLoopPathConfiguration Ω)
    (E : Finset Ω) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ ω ∈ E, b ≤ c.pathOverlap ω)
    (houtside : ∀ ω, 0 ≤ c.pathOverlap ω) :
    b * c.eventMass E ≤ c.weightedOverlap := by
  have hinside :
      b * c.eventMass E ≤ ∑ ω ∈ E, c.weight ω * c.pathOverlap ω := by
    rw [eventMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    calc
      b * c.weight ω = c.weight ω * b := by ring
      _ ≤ c.weight ω * c.pathOverlap ω :=
        mul_le_mul_of_nonneg_left (hE ω hω) (c.weight_nonneg ω)
  have hsubset :
      (∑ ω ∈ E, c.weight ω * c.pathOverlap ω) ≤
        ∑ ω ∈ (Finset.univ : Finset Ω), c.weight ω * c.pathOverlap ω := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
    intro ω hω hnot
    exact mul_nonneg (c.weight_nonneg ω) (houtside ω)
  exact hinside.trans (by simpa [weightedOverlap] using hsubset)

lemma all_odd_path_overlap_eq_one (c : FiniteLoopPathConfiguration Ω)
    (hodd : ∀ ω, Odd (c.path ω).count) :
    ∀ ω, c.pathOverlap ω = 1 := by
  intro ω
  have h := LoopOverlapWitness.overlap_eq_one
    ({ crossings := c.path ω, odd_count := hodd ω } : LoopOverlapWitness)
  change (signedOverlapMean (c.path ω) : ℝ) = 1
  exact_mod_cast h

lemma weightedOverlap_eq_one_of_all_odd (c : FiniteLoopPathConfiguration Ω)
    (hodd : ∀ ω, Odd (c.path ω).count) :
    c.weightedOverlap = 1 := by
  have ho := c.all_odd_path_overlap_eq_one hodd
  rw [weightedOverlap]
  simp_rw [ho, mul_one]
  simpa using c.normalized

lemma weightedOverlap_ge_odd_event (c : FiniteLoopPathConfiguration Ω)
    (E : Finset Ω) (hodd : ∀ ω ∈ E, Odd (c.path ω).count)
    (houtside : ∀ ω, 0 ≤ c.pathOverlap ω) :
    c.eventMass E ≤ c.weightedOverlap := by
  have hbound := c.weightedOverlap_lower_of_event E (b := (1 : ℝ)) (by positivity)
    (fun ω hω => by
      have h := LoopOverlapWitness.overlap_eq_one
        ({ crossings := c.path ω, odd_count := hodd ω hω } : LoopOverlapWitness)
      have heq : c.pathOverlap ω = 1 := by
        change (signedOverlapMean (c.path ω) : ℝ) = 1
        exact_mod_cast h
      simpa [heq]) houtside
  simpa using hbound

lemma weightedOverlap_pos_of_odd_event (c : FiniteLoopPathConfiguration Ω)
    (E : Finset Ω) (hmass : 0 < c.eventMass E)
    (hodd : ∀ ω ∈ E, Odd (c.path ω).count)
    (houtside : ∀ ω, 0 ≤ c.pathOverlap ω) :
    0 < c.weightedOverlap := by
  exact lt_of_lt_of_le hmass (c.weightedOverlap_ge_odd_event E hodd houtside)

lemma weightedOverlap_ge_odd_event_auto (c : FiniteLoopPathConfiguration Ω)
    (E : Finset Ω) (hodd : ∀ ω ∈ E, Odd (c.path ω).count) :
    c.eventMass E ≤ c.weightedOverlap := by
  exact c.weightedOverlap_ge_odd_event E hodd c.pathOverlap_nonneg

lemma weightedOverlap_pos_of_odd_event_auto (c : FiniteLoopPathConfiguration Ω)
    (E : Finset Ω) (hmass : 0 < c.eventMass E)
    (hodd : ∀ ω ∈ E, Odd (c.path ω).count) :
    0 < c.weightedOverlap := by
  exact lt_of_lt_of_le hmass (c.weightedOverlap_ge_odd_event_auto E hodd)

end FiniteLoopPathConfiguration

/-- A concrete direct current-test vector at one time scale. -/
structure DirectCurrentTestVector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (j : ℝ → V) (b C T : ℝ) where
  vector : V
  norm_le : ‖vector‖ ≤ C * Real.sqrt T
  overlap : ∀ s ∈ Set.Icc 0 T, b ≤ inner ℝ vector (j s)

/-- A concrete averaged current-test pair at one spatial scale. -/
structure AveragedCurrentTestVectors {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (j : ℝ → V) (b C R : ℝ) where
  G : V
  F : V
  G_norm_le : ‖G‖ ≤ C * Real.sqrt R
  G_overlap : 2 * b ≤ inner ℝ G (j 0)
  F_bound : ‖F‖ * Real.sqrt (R ^ 3) ≤ C * Real.sqrt (Estar (diffusion j) R)
  skew : ∀ s, 0 ≤ s → inner ℝ G (j s - j 0) = -inner ℝ F (integrated j s)

/-- Quantitative microscopic data that implies the abstract current-test
hypothesis.  The finite-chain identities above and the loop witness are
separate fields in applications, while this structure contains exactly the
large-scale inequalities needed for the implication. -/
structure MicroscopicCurrentTest {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (j : ℝ → V) where
  b : ℝ
  hb : 0 < b
  C : ℝ
  hC : 0 < C
  R₀ : ℝ
  hR₀ : 0 < R₀
  direct : ∀ᶠ T in Filter.atTop, ∃ Y : V, ‖Y‖ ≤ C * Real.sqrt T ∧
    ∀ s ∈ Set.Icc 0 T, b ≤ inner ℝ Y (j s)
  averaged : ∀ R, R₀ ≤ R → ∃ G F : V,
    ‖G‖ ≤ C * Real.sqrt R ∧ 2 * b ≤ inner ℝ G (j 0) ∧
    ‖F‖ * Real.sqrt (R ^ 3) ≤ C * Real.sqrt (Estar (diffusion j) R) ∧
    ∀ s, 0 ≤ s → inner ℝ G (j s - j 0) = -inner ℝ F (integrated j s)

/-- A vector-level microscopic certificate.  Unlike the existential
`CurrentTests` interface, this records the actual finite-volume test vectors
and their estimates. -/
structure MicroscopicCurrentVectorInput {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (j : ℝ → V) where
  b : ℝ
  hb : 0 < b
  C : ℝ
  hC : 0 < C
  R₀ : ℝ
  hR₀ : 0 < R₀
  direct : ∀ᶠ T in Filter.atTop,
    Nonempty (DirectCurrentTestVector j b C T)
  averaged : ∀ R, R₀ ≤ R →
    Nonempty (AveragedCurrentTestVectors j b C R)

def MicroscopicCurrentVectorInput.toMicroscopicCurrentTest
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (input : MicroscopicCurrentVectorInput j) :
    MicroscopicCurrentTest j := by
  refine
    { b := input.b
      hb := input.hb
      C := input.C
      hC := input.hC
      R₀ := input.R₀
      hR₀ := input.hR₀
      direct := ?_
      averaged := ?_ }
  · filter_upwards [input.direct] with T hT
    obtain ⟨Y⟩ := hT
    exact ⟨Y.vector, Y.norm_le, Y.overlap⟩
  · intro R hR
    obtain ⟨GF⟩ := input.averaged R hR
    exact ⟨GF.G, GF.F, GF.G_norm_le, GF.G_overlap, GF.F_bound, GF.skew⟩

theorem MicroscopicCurrentTest.direct_vectors
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (w : MicroscopicCurrentTest j) :
    ∀ᶠ T in Filter.atTop,
      Nonempty (DirectCurrentTestVector j w.b w.C T) := by
  filter_upwards [w.direct] with T hT
  obtain ⟨Y, hY, hy⟩ := hT
  exact ⟨⟨Y, hY, hy⟩⟩

theorem MicroscopicCurrentTest.averaged_vectors
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (w : MicroscopicCurrentTest j) (R : ℝ) (hR : w.R₀ ≤ R) :
    Nonempty (AveragedCurrentTestVectors j w.b w.C R) := by
  obtain ⟨G, F, hG, h0, hF, hskew⟩ := w.averaged R hR
  exact ⟨⟨G, F, hG, h0, hF, hskew⟩⟩

/-- Canonical vector-level form of any microscopic current-test witness. -/
def MicroscopicCurrentVectorInput.ofCurrentTest
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (w : MicroscopicCurrentTest j) :
    MicroscopicCurrentVectorInput j where
  b := w.b
  hb := w.hb
  C := w.C
  hC := w.hC
  R₀ := w.R₀
  hR₀ := w.hR₀
  direct := w.direct_vectors
  averaged := w.averaged_vectors

/-- The quantitative witness is exactly sufficient for `CurrentTests`. -/
theorem MicroscopicCurrentTest.currentTests
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (w : MicroscopicCurrentTest j) : CurrentTests j := by
  exact ⟨w.b, w.hb, w.C, w.hC, w.R₀, w.hR₀, w.direct, w.averaged⟩

theorem MicroscopicCurrentVectorInput.toCurrentTests
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (input : MicroscopicCurrentVectorInput j) :
    CurrentTests j :=
  MicroscopicCurrentTest.currentTests input.toMicroscopicCurrentTest

theorem MicroscopicCurrentVectorInput.ofCurrentTest_toCurrentTests
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (w : MicroscopicCurrentTest j) :
    CurrentTests j := by
  exact MicroscopicCurrentVectorInput.toCurrentTests
    (MicroscopicCurrentVectorInput.ofCurrentTest w)

/-- A compact package used by applications.  The finite identities and loop
geometry remain explicit hypotheses, while `current_test` supplies the
quantitative estimate needed by the transport theorem. -/
structure MicroscopicCurrentData {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (j : ℝ → V) where
  finite_continuity : ∀ L q U μ h, ContinuityEquation L q U μ h
  finite_boundary : ∀ L q U μ h, BoundaryCurrentEquation L q U μ h
  finite_conservation : ∀ L q U μ h, ConservationEquation L q U μ h
  loop : LoopOverlapWitness
  current_test : MicroscopicCurrentTest j

/-- Extract the abstract current test from the microscopic package. -/
theorem MicroscopicCurrentData.currentTests
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {j : ℝ → V} (d : MicroscopicCurrentData j) :
    CurrentTests j := d.current_test.currentTests

/-- The algebraic finite-chain part of the package can be filled without any
additional assumptions.  Only the loop witness and quantitative infinite-
volume current test remain to be supplied by a microscopic construction. -/
def finiteMicroscopicCurrentData
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {j : ℝ → V} (loop : LoopOverlapWitness)
    (test : MicroscopicCurrentTest j) : MicroscopicCurrentData j where
  finite_continuity := chain_continuity_equation
  finite_boundary := chain_boundary_current
  finite_conservation := chain_conservation_equation
  loop := loop
  current_test := test

def finiteMicroscopicCurrentData_of_vectors
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {j : ℝ → V} (loop : LoopOverlapWitness)
    (input : MicroscopicCurrentVectorInput j) : MicroscopicCurrentData j :=
  finiteMicroscopicCurrentData loop input.toMicroscopicCurrentTest

/-! The loop estimate and the vector-level current tests can be bundled without
identifying their two different physical meanings.  The event in the finite
path ensemble supplies a lower bound for the weighted overlap, while the
vector input supplies the direct and averaged current tests.  The field
`b_le_event_mass` is the explicit bridge between these two certificates. -/

structure LoopOverlapCurrentInput
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (j : ℝ → V) where
  configuration : FiniteLoopPathConfiguration Ω
  event : Finset Ω
  event_odd : ∀ ω ∈ event, Odd (configuration.path ω).count
  event_mass_pos : 0 < configuration.eventMass event
  loop : LoopOverlapWitness
  vectors : MicroscopicCurrentVectorInput j
  b_le_event_mass : vectors.b ≤ configuration.eventMass event

theorem LoopOverlapCurrentInput.weighted_overlap_nonneg
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    0 ≤ input.configuration.weightedOverlap := by
  exact input.configuration.weightedOverlap_nonneg
    input.configuration.pathOverlap_nonneg

theorem LoopOverlapCurrentInput.weighted_overlap_pos
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    0 < input.configuration.weightedOverlap := by
  exact input.configuration.weightedOverlap_pos_of_odd_event_auto
    input.event input.event_mass_pos input.event_odd

theorem LoopOverlapCurrentInput.overlap_dominates_test_scale
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    input.vectors.b ≤ input.configuration.weightedOverlap := by
  exact input.b_le_event_mass.trans
    (input.configuration.weightedOverlap_ge_odd_event_auto
      input.event input.event_odd)

/-- The loop estimate and a direct current test have the same explicit scale
`b`.  This theorem records the valid common lower bound without asserting an
unproved identification between the weighted loop overlap and an inner
product. -/
theorem LoopOverlapCurrentInput.overlap_to_inner_lower_bound
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) (T : ℝ)
    (test : DirectCurrentTestVector j input.vectors.b input.vectors.C T)
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    input.vectors.b ≤
      min input.configuration.weightedOverlap (inner ℝ test.vector (j s)) := by
  exact le_min input.overlap_dominates_test_scale (test.overlap s hs)

theorem LoopOverlapCurrentInput.currentTests
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    CurrentTests j :=
  input.vectors.toCurrentTests

noncomputable def LoopOverlapCurrentInput.toData
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    MicroscopicCurrentData j :=
  finiteMicroscopicCurrentData input.loop input.vectors.toMicroscopicCurrentTest

theorem LoopOverlapCurrentInput.toData_currentTests
    {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (input : LoopOverlapCurrentInput (Ω := Ω) j) :
    CurrentTests j :=
  input.toData.currentTests

end Hubbard

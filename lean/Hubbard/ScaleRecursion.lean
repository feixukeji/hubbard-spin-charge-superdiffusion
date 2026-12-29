module

public import Hubbard.Subballistic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The weighted recursion of Section 5

One application of the cubic identity is needed only above scale √R.
A parent has finitely many children. Their scales decrease by at least
a factor two, and the weighted mass contracts. The proof constructs
the alternating primitive by finite recursion and estimates its
generator error, including the stopped currents at the leaves.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : ℝ → V}

/-- A bound at all sufficiently large scales suffices. We use the primitive
at the threshold for smaller scales, enlarging the constant once. -/
def Section5Input.of_generator [CompleteSpace V] (F : CurrentFlow j)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (h : ∀ᶠ R : ℝ in atTop, ∃ P D : V, F.Generates P D ∧
      ‖P‖ ≤ C * R ∧ ‖j 0 - D‖ ≤ C * R ^ (-κ / 2)) : Section5Input j := by
  let A := Classical.choose (eventually_atTop.mp h)
  have hA := Classical.choose_spec (eventually_atTop.mp h)
  let B := max A 1
  have hb : 1 ≤ B := le_max_right _ _
  have hbc : C ≤ C * B := le_mul_of_one_le_right hC hb
  choose P D hgen hP hD using
    (fun R : ℝ => hA (max B R) ((le_max_left A 1).trans (le_max_left B R)))
  refine
    { expansion :=
        { κ := κ
          C := C * B
          evolution := F
          primitive := P
          defect := fun R t => ∫ s in (0:ℝ)..t, F.U s (j 0 - D R)
          κ_pos := hκ
          C_nonneg := hC.trans hbc
          expansion := fun {R t} _ _ => (hgen R).expansion t
          primitive_bound := ?_ }
      correlation := ⟨?_⟩ }
  · intro R hR
    apply (hP R).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    exact max_le (le_mul_of_one_le_right (zero_le_one.trans hb) hR)
      (le_mul_of_one_le_left (zero_le_one.trans hR) hb)
  · intro R t hR ht
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have ht' : 0 ≤ t := zero_le_one.trans ht
    apply (F.defect_bound (D R) ht').trans
    calc
      _ ≤ (C * (max B R) ^ (-κ / 2)) * t := mul_le_mul_of_nonneg_right (hD _) ht'
      _ ≤ (C * B * R ^ (-κ / 2)) * t := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hbc ?_ (by positivity) (hC.trans hbc)) ht'
        exact Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -κ / 2 ≤ 0)
          hR' (hR'.trans_le (le_max_right _ _)) (le_max_right _ _)
      _ = C * B * t * R ^ (-κ / 2) := by ring

/-- Single-scale hypotheses (iterate), together with the terminal norm
estimate from the separated-products lemma. Indices may encode all
admissible coefficients at the fixed outer scale R. -/
structure CubicSteps (F : CurrentFlow j) (R κ C : ℝ) where
  Node : Type
  root : Node
  J : Node → V
  d : Node → ℝ
  M : Node → ℝ
  root_J : J root = j 0
  root_scale : d root = R
  root_mass : M root = 1
  scale_pos : ∀ x, 0 < d x
  scale_le : ∀ x, d x ≤ R
  mass_nonneg : ∀ x, 0 ≤ M x
  stop : ∀ x, d x ≤ R ^ (1/2 : ℝ) → ‖J x‖ ≤ C * M x
  step : ∀ x, R ^ (1/2 : ℝ) < d x →
    ∃ (n : ℕ) (child : Fin n → Node) (P E : V),
      F.Generates P (J x + (∑ i, J (child i)) + E) ∧
      ‖P‖ ≤ C * d x * M x ∧
      ‖E‖ ≤ C * R ^ (-1/8 : ℝ) * M x ∧
      (∀ i, 2 * d (child i) ≤ d x) ∧
      (∑ i, (d x / d (child i)) ^ κ * M (child i)) ≤ M x / 2

namespace CubicSteps

variable {F : CurrentFlow j} {R κ C : ℝ} (S : CubicSteps F R κ C)

/-- The scale factor is measured from the root, also at stopped nodes. -/
def weight (x : S.Node) := (R / S.d x)^κ * S.M x

lemma mass_le_weight (hκ : 0 < κ) (x : S.Node) : S.M x ≤ S.weight x := by
  apply le_mul_of_one_le_left (S.mass_nonneg x)
  exact Real.one_le_rpow ((one_le_div (S.scale_pos x)).mpr (S.scale_le x)) hκ.le

lemma weight_nonneg (hκ : 0 < κ) (x : S.Node) : 0 ≤ S.weight x :=
  (S.mass_nonneg x).trans (S.mass_le_weight hκ x)

lemma weight_contract (x : S.Node) {n : ℕ} (child : Fin n → S.Node)
    (hg : (∑ i, (S.d x / S.d (child i)) ^ κ * S.M (child i)) ≤ S.M x / 2) :
    (∑ i, S.weight (child i)) ≤ S.weight x / 2 := by
  have hd := S.scale_pos x
  have hr := hd.trans_le (S.scale_le x)
  have he (i : Fin n) : S.weight (child i) =
      (R / S.d x)^κ * ((S.d x / S.d (child i))^κ * S.M (child i)) := by
    have hi := S.scale_pos (child i)
    rw [weight, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ hd.ne']
  simp_rw [he]
  rw [← Finset.mul_sum, weight, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

lemma stopped_mass (hκ : 0 < κ) (x : S.Node) (hd : S.d x ≤ R ^ (1/2 : ℝ)) :
    S.M x ≤ R ^ (-κ/2) * S.weight x := by
  have hx := S.scale_pos x
  have hr := hx.trans_le (S.scale_le x)
  rw [weight, ← mul_assoc]
  apply le_mul_of_one_le_left (S.mass_nonneg x)
  have he : R ^ (-κ / 2) * (R / R ^ (1/2 : ℝ)) ^ κ = 1 := by
    rw [Real.div_rpow hr.le (by positivity), ← Real.rpow_mul hr.le,
      ← mul_div_assoc, ← Real.rpow_add hr, show -κ / 2 + κ = 1/2 * κ by ring,
      div_self (by positivity)]
  apply he.ge.trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hr.le hx hd) hκ.le)
    (by positivity)


/-- A node admits a primitive with both estimates proportional to its
root-relative weight. The two factors of two sum the geometric series. -/
def Solvable (x : S.Node) : Prop :=
  ∃ P D : V, F.Generates P D ∧
    ‖P‖ ≤ 2 * C * R * S.weight x ∧
    ‖S.J x - D‖ ≤ 2 * C * R ^ (-κ/2) * S.weight x

lemma stopped (hκ : 0 < κ) (hC : 0 ≤ C) (x : S.Node) (hd : S.d x ≤ R ^ (1/2 : ℝ)) :
    S.Solvable x := by
  have hr := (S.scale_pos x).trans_le (S.scale_le x)
  have hw := S.weight_nonneg hκ x
  refine ⟨0, 0, F.generates_zero, ?_, ?_⟩
  · rw [norm_zero]
    positivity
  · rw [sub_zero]
    calc
      _ ≤ C * S.M x := S.stop x hd
      _ ≤ C * (R ^ (-κ/2) * S.weight x) :=
        mul_le_mul_of_nonneg_left (S.stopped_mass hκ x hd) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        linarith

private lemma sum_norm_budget {n : ℕ} (x : S.Node) (child : Fin n → S.Node)
    (hw : (∑ i, S.weight (child i)) ≤ S.weight x / 2)
    {A : ℝ} (hA : 0 ≤ A) (P : Fin n → V)
    (hp : ∀ i, ‖P i‖ ≤ 2 * A * S.weight (child i)) :
    ‖∑ i, P i‖ ≤ A * S.weight x := by
  calc
    _ ≤ ∑ i, ‖P i‖ := norm_sum_le _ _
    _ ≤ ∑ i, 2 * A * S.weight (child i) := Finset.sum_le_sum fun i _ => hp i
    _ ≤ 2 * A * (S.weight x / 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Solving the parent identity subtracts the children’s primitives.
The generator error has the opposite sign from the local step error. -/
lemma assemble (hr : 1 ≤ R) (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C)
    (x : S.Node) {n : ℕ} (child : Fin n → S.Node) {P E : V}
    (hgen : F.Generates P (S.J x + (∑ i, S.J (child i)) + E))
    (hp : ‖P‖ ≤ C * S.d x * S.M x)
    (he : ‖E‖ ≤ C * R ^ (-1/8 : ℝ) * S.M x)
    (hg : (∑ i, (S.d x / S.d (child i)) ^ κ * S.M (child i)) ≤ S.M x / 2)
    (ih : ∀ i, S.Solvable (child i)) :
    S.Solvable x := by
  have hr' := zero_lt_one.trans_le hr
  have hw := S.weight_contract x child hg
  have hm := S.mass_le_weight hκ x
  have hm' := S.mass_nonneg x
  have hd := S.scale_pos x
  unfold Solvable at ih
  choose A B hAB hA hB using ih
  refine ⟨P - ∑ i, A i, _, hgen.sub (CurrentFlow.Generates.sum Finset.univ
    (fun i _ => hAB i)), ?_, ?_⟩
  · have hh : ‖P‖ ≤ C * R * S.weight x := by
      apply hp.trans
      gcongr
      exact S.scale_le x
    have ha := S.sum_norm_budget x child hw (show 0 ≤ C * R by positivity) A
      (fun i => by rw [← mul_assoc]; exact hA i)
    exact (norm_sub_le _ _).trans (by linarith)
  · have hh : ‖E‖ ≤ C * R ^ (-κ/2) * S.weight x := by
      exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hC) hm hm' (by positivity))
    have hb := S.sum_norm_budget x child hw (show 0 ≤ C * R ^ (-κ/2) by positivity)
      (fun i => S.J (child i) - B i) (fun i => by rw [← mul_assoc]; exact hB i)
    have heq : S.J x - (S.J x + (∑ i, S.J (child i)) + E - ∑ i, B i) =
        -(∑ i, (S.J (child i) - B i)) - E := by
      rw [Finset.sum_sub_distrib]
      abel
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    linarith

/-- Finite depth follows from the halving of scales down to √R ≥ 1. -/
lemma solvable_of_le_pow (hr : 1 ≤ R) (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C)
    (m : ℕ) (x : S.Node) (hx : S.d x ≤ 2 ^ m) : S.Solvable x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact S.stopped hκ hC x (hx.trans (Real.one_le_rpow hr (by norm_num)))
  | succ m ih =>
    rcases le_or_gt (S.d x) (R ^ (1/2 : ℝ)) with hd | hd
    · exact S.stopped hκ hC x hd
    obtain ⟨n, child, P, E, hgen, hp, he, hscale, hg⟩ := S.step x hd
    refine S.assemble hr hκ hκ' hC x child hgen hp he hg (fun i => ih _ ?_)
    rw [pow_succ] at hx
    linarith [hscale i]

include S in
/-- The root estimates have no dependence on the number of terms or
on the depth. They also give the estimate for the actual generator. -/
theorem primitive (hr : 1 ≤ R) (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C) :
    ∃ P D : V, F.Generates P D ∧ ‖P‖ ≤ 2 * C * R ∧
      ‖j 0 - D‖ ≤ 2 * C * R ^ (-κ/2) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  have h := S.solvable_of_le_pow hr hκ hκ' hC m S.root (S.root_scale.le.trans hm.le)
  have hw : S.weight S.root = 1 := by
    rw [weight, S.root_scale, S.root_mass, div_self (zero_lt_one.trans_le hr).ne',
      Real.one_rpow, one_mul]
  simpa only [Solvable, S.root_J, hw, mul_one] using h

end CubicSteps

/-- The Section 5 input follows from the single-step bounds at sufficiently
large outer scales. The radius threshold may depend on all model parameters. -/
def Section5Input.of_cubic_steps [CompleteSpace V] (F : CurrentFlow j) {κ C : ℝ}
    (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C)
    (h : ∀ᶠ R : ℝ in atTop, Nonempty (CubicSteps F R κ C)) :
    Section5Input j := by
  apply Section5Input.of_generator F hκ (show 0 ≤ 2 * C by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with R hR hr
  obtain ⟨S⟩ := hR
  exact S.primitive hr hκ hκ' hC

@[simp] lemma Section5Input.of_cubic_steps_kappa [CompleteSpace V]
    (F : CurrentFlow j) {κ C : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C)
    (h : ∀ᶠ R : ℝ in atTop, Nonempty (CubicSteps F R κ C)) :
    (Section5Input.of_cubic_steps F hκ hκ' hC h).expansion.κ = κ := rfl

@[simp] lemma Section5Input.of_cubic_steps_evolution [CompleteSpace V]
    (F : CurrentFlow j) {κ C : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hC : 0 ≤ C)
    (h : ∀ᶠ R : ℝ in atTop, Nonempty (CubicSteps F R κ C)) :
    (Section5Input.of_cubic_steps F hκ hκ' hC h).expansion.evolution = F := rfl

end Hubbard

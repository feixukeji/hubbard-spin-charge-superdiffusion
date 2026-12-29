module

public import Hubbard.LineGibbsPropagation

/-!
# The real-time dynamics on the common momentum fibre

The translated differences are absolutely summable after evolution.
Preservation of their Fourier norm implies that the time action depends
only on the initial Fourier vector, also for vectors of zero Fourier norm.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line.GNS
open GibbsLR

variable (p : Model) (k : ℝ) {u v : Space p}

def Regular (u : Space p) := Summable (fun i => ‖F p i u‖)

theorem Regular.sub (hu : Regular p u) (hv : Regular p v) : Regular p (u-v) := by
  unfold Regular at *
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ (hu.add hv)
  intro i
  rw [map_sub]
  exact norm_sub_le _ _

theorem Regular.add (hu : Regular p u) (hv : Regular p v) : Regular p (u+v) := by
  unfold Regular at *
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ (hu.add hv)
  intro i
  rw [map_add]
  exact norm_add_le _ _

theorem Regular.smul (hu : Regular p u) (z : ℂ) : Regular p (z • u) := by
  unfold Regular at *
  simpa only [map_smul, norm_smul] using hu.mul_left ‖z‖

theorem regular_F (i : ℤ) (u : Space p) : Regular p (F p i u) := by
  apply summable_of_ne_finset_zero (s := {i})
  intro j hj
  rw [F_F_ne p (by simpa using hj), norm_zero]

theorem summable_envelope (t : ℝ) (d : ℕ) :
    Summable (fun i : ℤ => |(i:ℝ)| ^ d * envelope p t i) := by
  have hs := (summable_pow_exp_int d (show (0:ℝ) < 1 from zero_lt_one)).mul_right
    (GibbsLR.amplitude p * Real.exp (speed p * Real.exp 1 * |t| + 1))
  refine hs.congr fun i => ?_
  rw [envelope, sub_eq_add_neg, Real.exp_add _ (-|(i:ℝ)|), neg_one_mul]
  ring

theorem Regular.evolve (hu : Regular p u) (t : ℝ) : Regular p (run p t u) := by
  have he : Summable (envelope p t) := by
    simpa only [pow_zero, one_mul] using summable_envelope p t 0
  let D : ℤ × ℤ → ℝ := fun q => envelope p t (q.1-q.2) * ‖F p q.2 u‖
  have hs : Summable D := by
    apply displacement.summable_iff.mp
    have hs := he.mul_of_nonneg (show Summable _ from hu)
      (fun i => (envelope_pos p t i).le) (fun _ => norm_nonneg _)
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
      toFun q := (q.1, q.2 - q.1)
      invFun q := (q.1, q.2 + q.1)
      left_inv q := by ext <;> dsimp; omega
      right_inv q := by ext <;> dsimp; omega }
    refine (e.summable_iff.mpr hs).congr fun q => ?_
    simp only [Function.comp_apply, D, e, displacement, Equiv.coe_fn_mk, sub_sub_cancel]
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ hs.prod
  intro i
  let L := (F p i).comp (run p t).toContinuousLinearMap
  have hL : Summable (fun j => ‖L (F p j u)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.prod_factor i)
    intro j
    simpa only [F_F, L, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, D] using propagation p i j (F p j u) t
  have hsum := L.map_tsum (hasSum_F p u).summable
  rw [tsum_F] at hsum
  change ‖L u‖ ≤ _
  rw [hsum]
  apply (norm_tsum_le_tsum_norm hL).trans
  refine hL.tsum_le_tsum ?_ (hs.prod_factor i)
  intro j
  simpa only [F_F, L, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, D] using propagation p i j (F p j u) t

theorem fiber_sub (hu : Regular p u) (hv : Regular p v) :
    fiber p k (u-v) = fiber p k u - fiber p k v := by
  rw [fiber, fiber, fiber, ← (summable_piece p k hu).tsum_sub (summable_piece p k hv)]
  exact tsum_congr fun m => by rw [piece, piece, piece, map_sub, map_sub, smul_sub]

theorem fiber_add (hu : Regular p u) (hv : Regular p v) :
    fiber p k (u+v) = fiber p k u + fiber p k v := by
  rw [fiber, fiber, fiber, ← (summable_piece p k hu).tsum_add (summable_piece p k hv)]
  exact tsum_congr fun m => by rw [piece, piece, piece, map_add, map_add, smul_add]

theorem fiber_smul (u : Space p) (z : ℂ) :
    fiber p k (z • u) = z • fiber p k u := by
  rw [fiber, fiber, ← tsum_const_smul'']
  exact tsum_congr fun m => by rw [piece, piece, map_smul, map_smul, smul_comm]

theorem fiber_F (u : Space p) : fiber p k (F p 0 u) = F p 0 u := by
  rw [fiber, tsum_eq_single 0]
  · rw [piece, neg_zero, phase_zero_right, one_smul, shift_zero, F_F]
  · intro i hi
    rw [piece, F_F_ne p hi, map_zero, smul_zero]

theorem inner_fiber_run (hu : Regular p u) (hv : Regular p v) (t : ℝ) :
    inner ℂ (fiber p k (run p t u)) (fiber p k (run p t v)) =
      inner ℂ (fiber p k u) (fiber p k v) := by
  rw [inner_fiber p k (hu.evolve p t) (hv.evolve p t), inner_fiber p k hu hv]
  exact tsum_congr fun i => by rw [shift_run, LinearIsometry.inner_map_map]

theorem norm_fiber_run (hu : Regular p u) (t : ℝ) :
    ‖fiber p k (run p t u)‖ = ‖fiber p k u‖ := by
  have h : ‖fiber p k (run p t u)‖ ^ 2 = ‖fiber p k u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)
      (fiber p k u), inner_fiber_run p k hu hu]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem norm_F_flow (t : ℝ) (u : Space p) :
    ‖fiber p k (run p t (F p 0 u))‖ = ‖F p 0 u‖ := by
  rw [norm_fiber_run p k (regular_F p 0 u), fiber_F]

def action (t : ℝ) : Space p →L[ℂ] Space p :=
  LinearMap.mkContinuous
    { toFun := fun u => fiber p k (run p t (F p 0 u))
      map_add' := fun x y => by
        rw [map_add, map_add]
        exact fiber_add p k ((regular_F p 0 x).evolve p t) ((regular_F p 0 y).evolve p t)
      map_smul' := fun z x => by rw [map_smul, map_smul, fiber_smul, RingHom.id_apply] }
    1 (fun x => by
      rw [one_mul]
      exact (norm_F_flow p k t x).le.trans (norm_F_le p 0 x))

theorem action_apply (t : ℝ) (u : Space p) :
    action p k t u = fiber p k (run p t (F p 0 u)) := rfl

theorem norm_action (t : ℝ) (u : Space p) : ‖action p k t u‖ = ‖F p 0 u‖ :=
  norm_F_flow p k t u

theorem action_fiber (hu : Regular p u) (t : ℝ) :
    action p k t (fiber p k u) = fiber p k (run p t u) := by
  have hv := regular_F p 0 (fiber p k u)
  have he := norm_fiber_run p k (Regular.sub p hv hu) t
  rw [map_sub, fiber_sub p k (hv.evolve p t) (hu.evolve p t), fiber_sub p k hv hu,
    fiber_F, F_zero_fiber p k hu, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at he
  rw [action_apply, F_zero_fiber p k hu]
  exact he

theorem action_add (s t : ℝ) (u : Space p) :
    action p k (s+t) u = action p k s (action p k t u) := by
  rw [action_apply, run_add, action_apply p k t, action_fiber p k ((regular_F p 0 u).evolve p t)]

theorem action_zero (u : Space p) : action p k 0 u = F p 0 u := by
  rw [action_apply, run_zero, fiber_F]

theorem action_adjoint (t : ℝ) (u v : Space p) :
    inner ℂ (action p k t u) v = inner ℂ u (action p k (-t) v) := by
  have hf (s : ℝ) (w : Space p) : F p 0 (action p k s w) = action p k s w :=
    F_zero_fiber p k ((regular_F p 0 w).evolve p s)
  have hi (u v : Space p) :
      inner ℂ (action p k t u) (action p k t v) = inner ℂ (F p 0 u) (F p 0 v) := by
    rw [action_apply, action_apply, inner_fiber_run p k (regular_F p 0 u) (regular_F p 0 v),
      fiber_F, fiber_F]
  have he := hi u (action p k (-t) v)
  rw [← action_add, add_neg_cancel, action_zero, hf, ← inner_F, hf, inner_F, hf] at he
  exact he

def modulus : ℝ := 2 * ∑' i : ℤ, |(i:ℝ)| * envelope p 1 i

theorem modulus_nonneg : 0 ≤ modulus p :=
  mul_nonneg (by norm_num) (tsum_nonneg fun i =>
    mul_nonneg (abs_nonneg _) (envelope_pos p _ _).le)

theorem short_lipschitz (l : ℝ) {t : ℝ} (ht : |t| ≤ 1) (u : Space p) :
    ‖action p k t u - action p l t u‖ ≤ modulus p * |k-l| * ‖u‖ := by
  have hs : Summable (fun i : ℤ => |(i:ℝ)| * envelope p 1 i) := by
    simpa only [pow_one] using summable_envelope p 1 1
  have hm (i : ℤ) : |(i:ℝ)| * ‖F p i (run p t (F p 0 u))‖ ≤
      |(i:ℝ)| * envelope p 1 i * ‖u‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((propagation p i 0 u t).trans ?_) (abs_nonneg _)
    rw [sub_zero, envelope, envelope, abs_one]
    have h₀ := speed_nonneg p
    have h₁ := GibbsLR.amplitude_pos p
    gcongr
  have hw := Summable.of_nonneg_of_le (fun _ => by positivity) hm (hs.mul_right ‖u‖)
  refine (fiber_lipschitz p k l ((regular_F p 0 u).evolve p t) hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (hw.tsum_le_tsum hm (hs.mul_right ‖u‖))
    (by positivity : 0 ≤ 2 * |k-l|)).trans_eq ?_
  rw [modulus, hs.tsum_mul_right]
  ring

end Hubbard.Line.GNS

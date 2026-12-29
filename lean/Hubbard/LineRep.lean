module

public import Hubbard.LineCore
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-!
# The limiting operator seminorm on coherent box representatives

Quasi-local families are approximable by coherent local families on the whole
tail. The limit of the operator norms is a seminorm before passing to the
separated completion: changing any finite prefix leaves the seminorm unchanged.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable {X Y : Family}

/-- Limit norm of a family, used only after proving convergence. -/
def normLimit (X : Family) : ℝ := limUnder atTop fun n => ‖X n‖

namespace Quasi

theorem zero : Quasi 0 := Local.zero.quasi
theorem one : Quasi 1 := Local.one.quasi

theorem add (hx : Quasi X) (hy : Quasi Y) : Quasi (X + Y) := by
  intro ε hε
  obtain ⟨U, hu, h⟩ := hx (ε/2) (by positivity)
  obtain ⟨V, hv, k⟩ := hy (ε/2) (by positivity)
  refine ⟨U + V, hu.add hv, ?_⟩
  filter_upwards [h, k] with n hn kn
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le_of_le hn kn).trans (by linarith)

theorem smul (hx : Quasi X) (z : ℂ) : Quasi (z • X) := by
  intro ε hε
  obtain ⟨U, hu, h⟩ := hx (ε / (‖z‖+1)) (by positivity)
  refine ⟨z • U, hu.smul z, ?_⟩
  filter_upwards [h] with n hn
  simp only [Pi.smul_apply, ← smul_sub, norm_smul]
  exact (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) hn
    (norm_nonneg _) (by positivity)).trans (by rw [mul_div_cancel₀ _ (by positivity)])

theorem neg (hx : Quasi X) : Quasi (-X) := by simpa using hx.smul (-1)

theorem sub (hx : Quasi X) (hy : Quasi Y) : Quasi (X - Y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem adjoint (hx : Quasi X) : Quasi (star X) := by
  intro ε hε
  obtain ⟨U, hu, h⟩ := hx ε hε
  refine ⟨star U, hu.adjoint, ?_⟩
  filter_upwards [h] with n hn
  simpa only [Pi.star_apply, ← star_sub, norm_star] using hn

theorem mul (hx : Quasi X) (hy : Quasi Y) : Quasi (X * Y) := by
  intro ε hε
  obtain ⟨M, hM, hb⟩ := hy.bounded
  obtain ⟨U, hu, h⟩ := hx (ε / 2 / M) (by positivity)
  obtain ⟨K, hK, hk⟩ := hu.quasi.bounded
  obtain ⟨V, hv, k⟩ := hy (ε / 2 / K) (by positivity)
  refine ⟨U * V, hu.mul hv, ?_⟩
  filter_upwards [h, k, hb, hk] with n hn kn hbn hkn
  simp only [Pi.mul_apply]
  rw [show X n * Y n - U n * V n =
      (X n - U n) * Y n + U n * (Y n - V n) by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  apply (norm_add_le_of_le (norm_mul_le_of_le hn hbn) (norm_mul_le_of_le hkn kn)).trans
  rw [div_mul_cancel₀ _ hM.ne', mul_div_cancel₀ _ hK.ne']
  linarith

theorem norm_cauchy (hx : Quasi X) : CauchySeq (fun n => ‖X n‖) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨U, hu, h⟩ := hx (ε/3) (by positivity)
  obtain ⟨M, _, hm⟩ := hu.norm_eventually
  have htail : ∀ᶠ n : ℕ in atTop, dist ‖X n‖ M ≤ ε/3 := by
    filter_upwards [h, hm] with n hn hmn
    rw [← hmn, Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  refine ⟨N, ?_⟩
  intro m hnm n hnn
  have h₁ := hN m hnm
  have h₂ := hN n hnn
  rw [dist_comm] at h₂
  exact (dist_triangle _ M _).trans_lt (by linarith)

theorem tendsto_norm (hx : Quasi X) :
    Tendsto (fun n => ‖X n‖) atTop (𝓝 (normLimit X)) :=
  hx.norm_cauchy.tendsto_limUnder

end Quasi

/-- The pointwise unital star subalgebra of quasi-local representatives. -/
def quasiSubalgebra : StarSubalgebra ℂ Family where
  carrier := {X | Quasi X}
  add_mem' := Quasi.add
  mul_mem' := Quasi.mul
  star_mem' := Quasi.adjoint
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Quasi.one.smul z

/-- We use a type synonym to equip the subalgebra with the tail seminorm,
avoiding the product topology of the original family. -/
def Rep := ↥quasiSubalgebra

namespace Rep

instance : Ring Rep := inferInstanceAs (Ring ↥quasiSubalgebra)
instance : StarRing Rep := inferInstanceAs (StarRing ↥quasiSubalgebra)
instance : Algebra ℂ Rep := inferInstanceAs (Algebra ℂ ↥quasiSubalgebra)
instance : StarModule ℂ Rep := inferInstanceAs (StarModule ℂ ↥quasiSubalgebra)

def mk (hx : Quasi X) : Rep := (⟨X, hx⟩ : ↥quasiSubalgebra)
def val (x : Rep) : Family := (show ↥quasiSubalgebra from x).val
theorem quasi (x : Rep) : Quasi x.val := (show ↥quasiSubalgebra from x).property

@[simp] theorem val_mk (hx : Quasi X) : (mk hx).val = X := rfl
@[simp] theorem mk_val (x : Rep) : mk x.quasi = x := rfl
@[simp] theorem val_zero : (0 : Rep).val = 0 := rfl
@[simp] theorem val_one : (1 : Rep).val = 1 := rfl
@[simp] theorem val_add (x y : Rep) : (x+y).val = x.val + y.val := rfl
@[simp] theorem val_mul (x y : Rep) : (x*y).val = x.val * y.val := rfl
@[simp] theorem val_neg (x : Rep) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : Rep) : (x-y).val = x.val - y.val := rfl
@[simp] theorem val_smul (z : ℂ) (x : Rep) : (z • x).val = z • x.val := rfl
@[simp] theorem val_star (x : Rep) : (star x).val = star x.val := rfl

/-- The limit exists for each representative. All ring seminorm inequalities
therefore follow by taking ordinary limits of the corresponding matrix bounds. -/
def tailSeminorm : RingSeminorm Rep where
  toFun x := normLimit x.val
  map_zero' := by
    refine tendsto_nhds_unique (Quasi.tendsto_norm (0 : Rep).quasi) ?_
    simp
  neg' x := by
    refine tendsto_nhds_unique (-x).quasi.tendsto_norm ?_
    simpa only [val_neg, Pi.neg_apply, norm_neg] using x.quasi.tendsto_norm
  add_le' x y := le_of_tendsto_of_tendsto (x+y).quasi.tendsto_norm
    (x.quasi.tendsto_norm.add y.quasi.tendsto_norm)
    (Eventually.of_forall fun n => norm_add_le (x.val n) (y.val n))
  mul_le' x y := le_of_tendsto_of_tendsto (x*y).quasi.tendsto_norm
    (x.quasi.tendsto_norm.mul y.quasi.tendsto_norm)
    (Eventually.of_forall fun n => norm_mul_le (x.val n) (y.val n))

instance : SeminormedRing Rep := tailSeminorm.toSeminormedRing

theorem norm_def (x : Rep) : ‖x‖ = normLimit x.val := rfl

theorem tendsto_norm (x : Rep) : Tendsto (fun n => ‖x.val n‖) atTop (𝓝 ‖x‖) :=
  x.quasi.tendsto_norm

instance : NormedAlgebra ℂ Rep where
  norm_smul_le z x := le_of_tendsto_of_tendsto (z • x).tendsto_norm
    (x.tendsto_norm.const_mul ‖z‖)
    (Eventually.of_forall fun n => norm_smul_le z (x.val n))

instance : NormedStarGroup Rep where
  norm_star_le x := le_of_tendsto_of_tendsto (star x).tendsto_norm x.tendsto_norm
    (Eventually.of_forall fun n => (norm_star (x.val n)).le)

theorem norm_star_mul_self (x : Rep) : ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  refine tendsto_nhds_unique (star x * x).tendsto_norm ?_
  simpa only [val_mul, val_star, Pi.mul_apply, Pi.star_apply, CStarRing.norm_star_mul_self]
    using x.tendsto_norm.mul x.tendsto_norm

end Rep

end Hubbard.Line

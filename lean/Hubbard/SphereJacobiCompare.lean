module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform comparison for the triangular Jacobi equations

An integrating factor gives one-sided comparison on each level, including
at the initial endpoint. The rational barrier removes the quadratic growth
of the initial data by time one. The second barrier then gives exponential
decay uniformly in the level.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere.Jacobi
open Set

def rate (n : ℕ) : ℝ := ((n:ℝ)+1) * ((n:ℝ)+2)

def Evolves (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (M (n+1)) (rate n * (M n t - M (n+1) t)) (Ici 0) t

/-- Apply the mean value theorem to `exp(c*s) * u(s)` on `[a,t]`. -/
theorem integrating_factor {a t c : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (u du : ℝ → ℝ) (h₀ : u a ≤ 0)
    (hd : ∀ s ∈ Icc a t, HasDerivWithinAt u (du s) (Ici 0) s)
    (hle : ∀ s ∈ Icc a t, du s + c * u s ≤ 0) : u t ≤ 0 := by
  let F := fun s => Real.exp (c*s) * u s
  let F' := fun s => Real.exp (c*s) * (du s + c * u s)
  have hF (s : ℝ) (hs : s ∈ Icc a t) : HasDerivWithinAt F (F' s) (Icc a t) s := by
    have h := ((hasDerivAt_id' s).const_mul c).exp
    refine (h.hasDerivWithinAt.mul ((hd s hs).mono (Icc_subset_Ici_iff ht |>.mpr ha))).congr_deriv ?_
    unfold F'
    ring
  have hm : AntitoneOn F (Icc a t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Icc _ _)
      (fun s hs => (hF s hs).continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hle s (interior_subset hs)))
  have hend := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hFt : F t ≤ 0 := hend.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h₀)
  exact nonpos_of_mul_nonpos_right hFt (Real.exp_pos _)

variable {M : ℕ → ℝ → ℝ} {a : ℝ}

theorem upper (ha : 0 ≤ a) (hz : ∀ t : ℝ, 0 ≤ t → M 0 t = 0) (hd : Evolves M)
    (B dB : ℕ → ℝ → ℝ) (hb : ∀ t, a ≤ t → 0 ≤ B 0 t)
    (hinit : ∀ n, M n a ≤ B n a)
    (hB : ∀ n t, a ≤ t → HasDerivAt (B (n+1)) (dB (n+1) t) t)
    (hsup : ∀ n t, a ≤ t → rate n * (B n t - B (n+1) t) ≤ dB (n+1) t) :
    ∀ n t, a ≤ t → M n t ≤ B n t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [hz t (ha.trans ht)]
    exact hb t ht
  | succ n ih =>
    intro t ht
    refine sub_nonpos.mp (integrating_factor (c := rate n) ha ht (M (n+1) - B (n+1))
      (fun s => rate n * (M n s - M (n+1) s) - dB (n+1) s)
      (sub_nonpos.mpr (hinit _)) ?_ ?_)
    · intro s hs
      exact (hd n s (ha.trans hs.1)).sub (hB n s hs.1).hasDerivWithinAt
    · intro s hs
      simp only [Pi.sub_apply]
      have h := mul_le_mul_of_nonneg_left (ih s hs.1) (show 0 ≤ rate n by unfold rate; positivity)
      linarith [hsup n s hs.1]

theorem compare (ha : 0 ≤ a) (hz : ∀ t : ℝ, 0 ≤ t → M 0 t = 0) (hd : Evolves M)
    (B dB : ℕ → ℝ → ℝ) (hb : ∀ t, a ≤ t → 0 ≤ B 0 t)
    (hinit : ∀ n, |M n a| ≤ B n a)
    (hB : ∀ n t, a ≤ t → HasDerivAt (B (n+1)) (dB (n+1) t) t)
    (hsup : ∀ n t, a ≤ t → rate n * (B n t - B (n+1) t) ≤ dB (n+1) t) :
    ∀ n t, a ≤ t → |M n t| ≤ B n t := by
  have hneg : Evolves (-M) := by
    intro n t ht
    refine (hd n t ht).neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have pos := upper ha hz hd B dB hb (fun n => (le_abs_self _).trans (hinit n)) hB hsup
  have neg := upper ha (M := -M) (fun t ht => by simp [hz t ht]) hneg B dB hb
    (fun n => (neg_le_abs _).trans (hinit n)) hB hsup
  intro n t ht
  exact abs_le.mpr ⟨neg_le.mp (neg n t ht), pos n t ht⟩

def root (n : ℕ) (t : ℝ) : ℝ := n / (1 + (n:ℝ)*t/2)

def early (n : ℕ) (t : ℝ) : ℝ := (root n t)^2

theorem early_deriv (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (early n) (-(root n t)^3) t := by
  have h := (((hasDerivAt_id' t).const_mul (n:ℝ)).div_const 2).const_add 1
  refine (((hasDerivAt_const t (n:ℝ)).div h (by positivity)).pow 2).congr_deriv ?_
  unfold root
  norm_num
  field_simp

/-- The gap of the unsquared barriers controls the cubic derivative. -/
theorem root_gap (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (root (n+1) t)^2 ≤ rate n * (root (n+1) t - root n t) := by
  have he : root (n+1) t - root n t =
      1 / ((1 + ((n:ℝ)+1)*t/2) * (1 + (n:ℝ)*t/2)) := by
    unfold root
    rw [Nat.cast_succ]
    field_simp
    ring
  rw [he, root, Nat.cast_succ, rate]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht]

theorem early_supersolution (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rate n * (early n t - early (n+1) t) ≤ -(root (n+1) t)^3 := by
  have hp (j : ℕ) : 0 ≤ root j t := by unfold root; positivity
  have h := mul_le_mul_of_nonneg_right (root_gap n ht) (add_nonneg (hp (n+1)) (hp n))
  unfold early
  linarith only [h, mul_nonneg (sq_nonneg (root (n+1) t)) (hp n)]

theorem early_bound (hz : ∀ t : ℝ, 0 ≤ t → M 0 t = 0) (hd : Evolves M)
    (hi : ∀ n : ℕ, |M n 0| ≤ (n:ℝ)^2) :
    ∀ n t, 0 ≤ t → |M n t| ≤ early n t :=
  compare le_rfl hz hd early (fun n t => -(root n t)^3)
    (fun _ _ => sq_nonneg _) (fun n => by simpa [early, root] using hi n)
    (fun n _ ht => early_deriv (n+1) ht) (fun n _ ht => early_supersolution n ht)

def late (n : ℕ) (t : ℝ) : ℝ := 8 * ((n:ℝ) / (n+1)) * Real.exp (1-t)

theorem early_one_le_late (n : ℕ) : early n 1 ≤ late n 1 := by
  cases n with
  | zero => simp [early, root, late]
  | succ n =>
    have hr : root (n+1) 1 ≤ 2 := by
      unfold root
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h : early (n+1) 1 ≤ 2^2 :=
      pow_le_pow_left₀ (by unfold root; positivity) hr _
    refine h.trans ?_
    rw [late, sub_self, Real.exp_zero, mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem late_deriv (n : ℕ) (t : ℝ) : HasDerivAt (late n) (-late n t) t := by
  refine (((hasDerivAt_id' t).const_sub 1).exp.const_mul
    (8 * ((n:ℝ)/(n+1)))).congr_deriv ?_
  unfold late
  ring

theorem late_le (n : ℕ) (t : ℝ) : late n t ≤ 8 * Real.exp (1-t) := by
  have h : (n:ℝ)/(n+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h) (Real.exp_pos _).le

theorem late_supersolution (n : ℕ) (t : ℝ) :
    rate n * (late n t - late (n+1) t) ≤ -late (n+1) t := by
  refine le_trans (le_of_eq ?_) (neg_le_neg (late_le (n+1) t))
  unfold rate late
  rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring]
  field_simp
  ring

theorem decay (hz : ∀ t : ℝ, 0 ≤ t → M 0 t = 0)
    (hi : ∀ n : ℕ, |M n 0| ≤ (n:ℝ)^2) (hd : Evolves M) (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    |M n t| ≤ (8 * Real.exp 1) * Real.exp (-t) := by
  have hb := compare zero_le_one hz hd late (fun k s => -late k s) (by simp [late])
    (fun k => (early_bound hz hd hi k 1 zero_le_one).trans (early_one_le_late k))
    (fun k s _ => late_deriv (k+1) s) (fun k s _ => late_supersolution k s)
  refine ((hb n t ht).trans (late_le n t)).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add, mul_assoc]

end Hubbard.Sphere.Jacobi

module

public import Hubbard.CubicKernel
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic separation of the three new sites in the cubic replacement

The exact decomposition includes the last scale at or above the prescribed
threshold. The leftover term is confined to a near collision. The argument
is pointwise on the real line, hence applies to every shifted lattice.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

def minGap (x y z : ℝ) := min (min |y-x| |z-x|) |z-y|

def diameter (x y z : ℝ) := max (max |y-x| |z-x|) |z-y|

def zeta (θ : ℝ → ℝ) (a x y z : ℝ) :=
  (1-θ ((y-x)/a)) * (1-θ ((z-x)/a)) * (1-θ ((z-y)/a))

def dyadic (ℓ : ℝ) (n : ℕ) := ℓ / (2:ℝ)^n

def layer (θ : ℝ → ℝ) (ℓ : ℝ) (n : ℕ) (x y z : ℝ) :=
  zeta θ (dyadic ℓ n) x y z - zeta θ (2 * dyadic ℓ n) x y z

variable {θ : ℝ → ℝ} {ℓ a x y z : ℝ} {n : ℕ}

theorem minGap_le_diameter (x y z : ℝ) : minGap x y z ≤ diameter x y z :=
  (min_le_right ..).trans (le_max_right ..)

theorem zeta_zero (hθ : Cutoff θ) (ha : 0 < a) (h : minGap x y z ≤ a) :
    zeta θ a x y z = 0 := by
  have he (u : ℝ) (hu : |u| ≤ a) : θ (u/a) = 1 := by
    apply hθ.plateau
    rwa [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]
  simp only [minGap, min_le_iff] at h
  rcases h with (h | h) | h <;> simp [zeta,he _ h]

theorem zeta_one (hθ : Cutoff θ) (ha : 0 < a) (h : 2*a ≤ minGap x y z) :
    zeta θ a x y z = 1 := by
  have he (u : ℝ) (hu : 2*a ≤ |u|) : θ (u/a) = 0 := by
    apply hθ.outside
    rwa [abs_div,abs_of_pos ha,le_div_iff₀ ha]
  simp only [minGap, le_min_iff] at h
  simp [zeta, he _ h.1.1, he _ h.1.2, he _ h.2]

theorem zeta_unit (hθ : Cutoff θ) (hn : ∀ u, 0 ≤ θ u) (a x y z : ℝ) :
    zeta θ a x y z ∈ Set.Icc (0:ℝ) 1 := by
  have h (v : ℝ) : 1 - θ v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((le_abs_self _).trans (hθ.bounded v)), sub_le_self _ (hn v)⟩
  have hm {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      u*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩
  exact hm (hm (h _) (h _)) (h _)

theorem layer_bound (hθ : Cutoff θ) (hn : ∀ u, 0 ≤ θ u) (ℓ : ℝ) (n : ℕ) (x y z : ℝ) :
    |layer θ ℓ n x y z| ≤ 1 := by
  obtain ⟨hu,hu'⟩ := zeta_unit hθ hn (dyadic ℓ n) x y z
  obtain ⟨hv,hv'⟩ := zeta_unit hθ hn (2*dyadic ℓ n) x y z
  rw [layer,abs_le]
  constructor <;> linarith

theorem dyadic_pos (hℓ : 0 < ℓ) (n : ℕ) : 0 < dyadic ℓ n := by
  unfold dyadic
  positivity

@[simp] theorem dyadic_zero (ℓ : ℝ) : dyadic ℓ 0 = ℓ := by simp [dyadic]

theorem dyadic_succ (ℓ : ℝ) (n : ℕ) : 2 * dyadic ℓ (n+1) = dyadic ℓ n := by
  rw [dyadic,dyadic,pow_succ]
  field_simp

theorem dyadic_anti (hℓ : 0 ≤ ℓ) : Antitone (dyadic ℓ) := by
  intro i j hij
  exact div_le_div_of_nonneg_left hℓ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij)

theorem dyadic_le (hℓ : 0 ≤ ℓ) (n : ℕ) : dyadic ℓ n ≤ ℓ :=
  (dyadic_anti hℓ (Nat.zero_le n)).trans_eq (dyadic_zero _)

theorem layer_support (hθ : Cutoff θ) (hℓ : 0 < ℓ) (h : layer θ ℓ n x y z ≠ 0) :
    dyadic ℓ n < minGap x y z ∧ minGap x y z < 4 * dyadic ℓ n := by
  have hd := dyadic_pos hℓ n
  constructor
  · by_contra! hg
    exact h (by rw [layer,zeta_zero hθ hd hg,zeta_zero hθ (by positivity) (by linarith),sub_self])
  · by_contra! hg
    exact h (by rw [layer,zeta_one hθ hd (by linarith),zeta_one hθ (by positivity)
      (by linarith),sub_self])

theorem layer_sum (θ : ℝ → ℝ) (ℓ : ℝ) (N : ℕ) (x y z : ℝ) :
    ∑ n ∈ Finset.range (N+1), layer θ ℓ n x y z =
      zeta θ (dyadic ℓ N) x y z - zeta θ (2*ℓ) x y z := by
  induction N with
  | zero => simp [layer]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, layer, dyadic_succ]
    ring

theorem exists_last_layer (ha : 0 < a) (hal : a ≤ ℓ) :
    ∃ N : ℕ, (∀ n, n ≤ N ↔ a ≤ dyadic ℓ n) ∧ dyadic ℓ N < 2*a := by
  have hℓ := ha.trans_le hal
  have h : ∃ n : ℕ, dyadic ℓ n < a := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (ℓ/a) (by norm_num : (1:ℝ) < 2)
    refine ⟨n,(div_lt_iff₀ (by positivity)).mpr ?_⟩
    rwa [mul_comm, ← div_lt_iff₀ ha]
  let N := Nat.find h
  have hN : dyadic ℓ N < a := Nat.find_spec h
  have hp : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,dyadic_zero] at hN
    exact hN.not_ge hal
  refine ⟨N-1,fun n => ?_,?_⟩
  · constructor
    · intro hn
      exact le_of_not_gt (Nat.find_min h (show n < N by omega))
    · intro hn
      by_contra! hm
      exact hN.not_ge (hn.trans (dyadic_anti hℓ.le (show N ≤ n by omega)))
  · rw [← dyadic_succ, Nat.sub_add_cancel hp]
    exact mul_lt_mul_of_pos_left hN (by norm_num)

/-- The near-collision term vanishes outside the threshold enlarged by four. -/
theorem layer_decomposition (hθ : Cutoff θ) (ha : 0 < a) (hal : a ≤ ℓ) :
    ∃ N : ℕ, (∀ n, n ≤ N ↔ a ≤ dyadic ℓ n) ∧
      ∀ x y z, diameter x y z ≤ 2*ℓ →
        (∑ n ∈ Finset.range (N+1), layer θ ℓ n x y z) = zeta θ (dyadic ℓ N) x y z ∧
        (4*a ≤ minGap x y z → zeta θ (dyadic ℓ N) x y z = 1) := by
  obtain ⟨N,hN,hsmall⟩ := exists_last_layer ha hal
  have hℓ := ha.trans_le hal
  refine ⟨N,hN,fun x y z h => ?_⟩
  rw [layer_sum,zeta_zero hθ (by positivity) ((minGap_le_diameter x y z).trans h), sub_zero]
  exact ⟨rfl,fun hg => zeta_one hθ (dyadic_pos hℓ N) (by linarith)⟩

end Hubbard.Line.Cubic

module

public import Hubbard.TraceSystem

/-!
# Truncation of the Brownian degree counter

An Euler step cannot decrease degree. In a product ending in the low
block, the last intermediate state therefore belongs to that block too.
For the scalar counter the first off-diagonal entry accumulates the
third coordinate of the driving increments.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal
namespace Hubbard.TraceSystem
open Line RingSeries TraceBrownian TraceReplica

variable {K q : ℕ}

private def liftLevel (h : q ≤ K) (x : Level q) : Level K :=
  (⟨x.1.val, by omega⟩, x.2)

private theorem lift_injective (h : q ≤ K) : Function.Injective (liftLevel h) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp [liftLevel, Fin.ext_iff]

private theorem step_low (h : q ≤ K) (b : Bool) (ξ : ℝ) (N : ℕ) (u : Fin 3 → ℝ)
    (x y : Level q) :
    step (D K b ξ) (noise K b) N u (liftLevel h x) (liftLevel h y) =
      step (D q b ξ) (noise q b) N u x y := by
  simp only [step, Matrix.of_apply, Matrix.one_apply, (lift_injective h).eq_iff]
  rfl

private theorem step_from_above (h : q ≤ K) (b : Bool) (ξ : ℝ) (N : ℕ) (u : Fin 3 → ℝ)
    (y : Level q) {x : Level K} (hx : x ∉ Set.range (liftLevel h)) :
    step (D K b ξ) (noise K b) N u x (liftLevel h y) = 0 := by
  have hq : q < x.1.val := by
    by_contra! hn
    exact hx ⟨(⟨x.1.val, by omega⟩, x.2), rfl⟩
  have hn : x ≠ liftLevel h y := fun he => hx ⟨y, he.symm⟩
  have h₁ : x.1.val + 1 ≠ (liftLevel h y).1.val := by simp only [liftLevel]; omega
  have h₂ : x.1.val + 2 ≠ (liftLevel h y).1.val := by simp only [liftLevel]; omega
  simp [step, affine, Matrix.one_apply, hn, D, noise, h₁, h₂]

private theorem prod_low (h : q ≤ K) (b : Bool) (ξ : ℝ) (N : ℕ)
    {r : ℕ} (u : Fin r → Fin 3 → ℝ) (x y : Level q) :
    (List.ofFn fun i => step (D K b ξ) (noise K b) N (u i)).prod
        (liftLevel h x) (liftLevel h y) =
      (List.ofFn fun i => step (D q b ξ) (noise q b) N (u i)).prod x y := by
  induction r generalizing y with
  | zero => simp [Matrix.one_apply, (lift_injective h).eq_iff]
  | succ r ih =>
    simp only [List.ofFn_succ', List.prod_concat, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective _ (lift_injective h) _ _ ?_ ?_
    · intro z hz
      rw [step_from_above h b ξ N _ y hz, mul_zero]
    · intro z
      rw [ih (fun i => u i.castSucc) z, step_low]

private theorem coeff_low (h : q ≤ K) (b : Bool) (ξ : ℝ) (ω : Ω) (i j : Fin 2) :
    coeff K b ξ ω q i j = coeff q b ξ ω q i j := by
  have hq : liftLevel h (readLevel q q j) = readLevel K q j := by
    simp [liftLevel, readLevel, min_eq_left h]
  simp only [coeff, solution, Matrix.of_apply]
  refine congrArg (limUnder atTop) (funext fun k => ?_)
  rw [← hq]
  exact prod_low h b ξ (2^k) (fun t => inc (2^k) t ω) (0,i) (readLevel q q j)

/-- The coefficient of degree `q` is independent of any larger cutoff.
The finite Euler sequences agree even on exceptional sample paths. -/
theorem coeff_truncate (h : q ≤ K) (ξ : ℝ) (ω : Ω) (i j : Fin 2) :
    coeff K false ξ ω q i j = coeff q false ξ ω q i j :=
  coeff_low h false ξ ω i j

private theorem scalar_mul (ξ : ℝ) (N : ℕ) (u : Fin 3 → ℝ)
    (A : Matrix (Level 1) (Level 1) ℂ) :
    (A * step (D 1 true ξ) (noise 1 true) N u) (0,0) (0,0) = A (0,0) (0,0) ∧
    (A * step (D 1 true ξ) (noise 1 true) N u) (0,0) (1,0) =
      A (0,0) (0,0) * (u 2 : ℂ) + A (0,0) (1,0) := by
  norm_num [Matrix.mul_apply, Level, Fintype.sum_prod_type, Fin.sum_univ_two, step,
    Matrix.one_apply, affine, D, noise, vectorEntry, diagSlot, RingCrossGenerator.c,
    Fin.sum_univ_three]
  simp [mul_add, Finset.sum_add_distrib, mul_ite, add_comm]

private theorem scalar_prod (ξ : ℝ) (N : ℕ) {r : ℕ} (u : Fin r → Fin 3 → ℝ) :
    let A := (List.ofFn fun t => step (D 1 true ξ) (noise 1 true) N (u t)).prod
    A (0,0) (0,0) = 1 ∧ A (0,0) (1,0) = ∑ t, (u t 2 : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := ih (fun i => u i.castSucc)
    have ha := scalar_mul ξ N (u (Fin.last r))
      (List.ofFn fun i : Fin r => step (D 1 true ξ) (noise 1 true) N (u i.castSucc)).prod
    dsimp only
    rw [List.ofFn_succ', List.prod_concat, Fin.sum_univ_castSucc]
    exact ⟨ha.1.trans hp.1, ha.2.trans (by rw [hp.1, hp.2, one_mul, add_comm])⟩

private theorem scalar_E (ξ : ℝ) (ω : Ω) {N : ℕ} (hN : 0 < N) :
    E (D 1 true ξ) (noise 1 true) N ω (0,0) (readLevel 1 1 0) =
      ((B 2 1 ω - B 2 0 ω : ℝ) : ℂ) := by
  refine (scalar_prod ξ N (fun t => inc N t ω)).2.trans ?_
  rw [← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  let f := fun i : ℕ => B 2 ((i : ℝ≥0) / N) ω
  calc
    _ = ∑ t : Fin N, (f (t.val+1) - f t.val) := by simp [inc, Δ, f]
    _ = f N - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub]
    _ = _ := by simp [f, div_self (by positivity : (N : ℝ≥0) ≠ 0)]

/-- The first scalar coefficient is the longitudinal Brownian endpoint. -/
theorem coeff_scalar (hK : 1 ≤ K) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, coeff K true ξ ω 1 0 0 = (m ω : ℂ) := by
  filter_upwards [B_zero_ae 2, W_ae_eq_B 2 1] with ω h₀ h₁
  rw [coeff_low hK, coeff, solution, Matrix.of_apply, m, h₁]
  have ht : Tendsto (fun k : ℕ =>
      E (D 1 true ξ) (noise 1 true) (2^k) ω (0,0) (readLevel 1 1 0))
      atTop (𝓝 (B 2 1 ω : ℂ)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    simpa only [h₀, sub_zero] using (scalar_E ξ ω (N := 2^k) (by positivity)).symm
  exact ht.limUnder_eq

end Hubbard.TraceSystem

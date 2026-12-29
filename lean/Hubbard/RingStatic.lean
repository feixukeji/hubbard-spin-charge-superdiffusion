module

public import Hubbard.RingGenerator
public import Hubbard.RingReadError
public import Hubbard.RingPolyEstimate

/-! # Uniform static estimates with the infinite-volume tensor generator -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingTest Real

variable (p : Model)

/-- The target matrix powers have no dependence on the physical length. -/
def limitWord (p : Model) (b : Bool) (s : List ℕ) (u : ℕ) : ℂ :=
  let D := u+s.sum
  if Even D then
    readPower (slots s u) (D/2) b (generator p D (slots s u))
  else 0

theorem projected_limit (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ (b : Bool) (s : List ℕ) (u : ℕ),
      (∀ k ∈ s, 0 < k) → 0 < u+s.sum →
      ‖projected p n b s u - limitWord p b s u‖ ≤
        exp (C * (((u+s.sum:ℕ):ℝ)+1)^3) / ((2*n:ℕ):ℝ) := by
  obtain ⟨B,hB,hg⟩ := generator_bound p
  obtain ⟨E,_,he⟩ := transfer_limit p hh hβ hu
  obtain ⟨C,hC,h⟩ := readPower_error (max B E) (hB.trans (le_max_left ..))
  refine ⟨C,hC,?_⟩
  intro n inst hn b s u hs hd
  dsimp only [limitWord]
  split
  · next hD =>
      let D := u+s.sum
      have hd' : D = 2*(D/2) := by rw [Nat.even_iff] at hD; unfold D; omega
      have hlen : (slots s u).length ≤ D := by
        simp only [slots,List.length_append,List.length_replicate,List.length_map]
        exact Nat.add_le_add_left (list_length_le hs) _
      have hq (k) (hk : k ∈ s) : k ≤ D :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (Nat.le_add_left _ _)
      rw [projected_power p n hd s u b hq hd']
      refine h D D (D/2) _ le_rfl (Nat.div_le_self ..) hlen _
        (by exact_mod_cast (by omega : 1 ≤ 2*n)) _ _ ?_ ?_ b
      · exact fun c x y => (hg _ _ c x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      · exact fun c x y => (he n hn _ _ c x y).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))
  · next hD =>
      rw [projected,blockValue_odd p n s u (Nat.not_even_iff_odd.mp hD),mul_zero,sub_zero,norm_zero]
      positivity

theorem cost_increase {C E : ℝ} (hC : 0 < C) (hE : C+1 ≤ E) (N : ℕ) :
    2 * momentCost C N ≤ momentCost E N := by
  have h : 1 ≤ ((N:ℝ)+1)^C := Real.one_le_rpow (by simp) hC.le
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [momentCost,momentCost]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  refine le_trans ?_ (mul_le_mul hE (rpow_le_rpow_of_exponent_le (by simp) (by linarith : C ≤ E))
    (by positivity) (by linarith))
  linarith

private theorem absorb_volume {C E : ℝ} (hC : 0 < C) (hE : 3+27*C ≤ E)
    (N D : ℕ) (hd : D ≤ 2*N+2) {L : ℝ} (hL : 1 ≤ L) :
    exp (2*(N:ℝ)^2) * (exp (C*((D:ℝ)+1)^3) / L) ≤
      momentCost E N * L^(-1/2:ℝ) := by
  rw [← mul_div_assoc,← exp_add,div_eq_mul_inv,← Real.rpow_neg_one,momentCost]
  refine mul_le_mul (exp_le_exp.mpr ?_) (rpow_le_rpow_of_exponent_le hL (by norm_num))
    (by positivity) (exp_pos _).le
  have hs : (D:ℝ) ≤ 2*N+2 := by exact_mod_cast hd
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hd' := pow_le_pow_left₀ (by positivity : 0 ≤ (D:ℝ)+1)
    (by linarith : (D:ℝ)+1 ≤ 3*((N:ℝ)+1)) 3
  rw [mul_pow] at hd'
  have he : ((N:ℝ)+1)^3 ≤ ((N:ℝ)+1)^E := by
    rw [← Real.rpow_natCast ((N:ℝ)+1) 3]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hy : (N:ℝ)^2 ≤ ((N:ℝ)+1)^3 :=
    (pow_le_pow_left₀ hn (by linarith : (N:ℝ) ≤ N+1) _).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  refine le_trans ?_ (mul_le_mul hE he (by positivity) (by linarith))
  linarith [mul_le_mul_of_nonneg_left hd' hC.le,show 0 ≤ ((N:ℝ)+1)^3 by positivity]

variable {ι : Type*}

/-- All three finite-volume estimates for one and the same Hermitian
polynomial. Both comparison values are fixed finite tensor expressions. -/
theorem tensor_moments (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C₀ > (0:ℝ), ∀ C ≥ C₀, ∀ (N : ℕ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) [NeZero n], 8 ≤ n →
        ‖ringExpect p (test p s z q n ^ 2) - squareValue (limitWord p) s z q‖ ≤
          momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
        ‖ringExpect p (RingWindow.total .spin n * test p s z q n) -
          pointValue (limitWord p) s z q‖ ≤ momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
        ringNorm p (derivative p (test p s z q n)) ≤
          momentCost C N * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨C₁,hC₁,h₁⟩ := poly_estimate (ι := ι) p hh
  obtain ⟨C₂,hC₂,h₂⟩ := merror (ι := ι) p hh hu
  obtain ⟨c,hc,h₃⟩ := projected_limit p hh hβ hu
  let A := max C₁ (3+27*c)
  have hA : C₁ ≤ A := le_max_left ..
  have hA' : 3+27*c ≤ A := le_max_right ..
  refine ⟨max (A+1) C₂,hC₂.trans_le (le_max_right ..),?_⟩
  intro C hC N s z q had n inst hn
  have h := h₁ A hA N s z q had n (by omega)
  have he := values_error (F := projected p n) (G := limitWord p) had
    (show 0 ≤ momentCost A N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) by unfold momentCost; positivity)
    (fun b t u ht hd hN => (mul_le_mul_of_nonneg_left (h₃ n hn b t u ht hd) (exp_pos _).le).trans
      (absorb_volume hc hA' N _ hN (by exact_mod_cast (by omega : 1 ≤ 2*n))))
  have hsum : momentCost A N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) +
      momentCost A N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ≤ momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_increase (hC₁.trans_le hA)
      (le_trans (le_max_left ..) hC) N) (by positivity)
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h.2 he.2).trans hsum),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h.1 he.1).trans hsum),
    h₂ C ((le_max_right ..).trans hC) N s z q had n (by omega)⟩

end Hubbard.RingSeries

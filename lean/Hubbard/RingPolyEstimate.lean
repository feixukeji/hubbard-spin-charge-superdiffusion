module

public import Hubbard.RingPolyEstimateSum
public import Hubbard.RingPathEstimate

/-!
# The two static estimates for admissible ring polynomials

Reversing the list realizes the adjoint of the ordered product. The
normalized spin commutes with each trace coefficient, so multiplication
of two test words concatenates the lists and raises the spin power to two.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingMarked Gaussian RingTest Finset

variable (p : Model) {n : ℕ} [NeZero n]

theorem star_ordered_product (q : List ℕ) :
    star ((q.map (fun k => X p (2*n) k)).prod) =
      (q.reverse.map (fun k => X p (2*n) k)).prod := by
  induction q with
  | nil => simp
  | cons k q ih =>
    rw [List.map_cons, List.prod_cons, star_mul, X_self, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

theorem scalarWord_mul (a b : List ℕ) :
    scalarWord p n a 1 * scalarWord p n b 1 = scalarWord p n (a ++ b) 2 := by
  let M := normalizedSpin p (2*n)
  let A := (a.map (fun k => X p (2*n) k)).prod
  let B := (b.map (fun k => X p (2*n) k)).prod
  have hc : Commute M A := product_comm p a
  simp only [scalarWord, pow_one, sq, List.map_append, List.prod_append]
  change (M*A)*(M*B) = (M*M)*(A*B)
  rw [mul_assoc, ← mul_assoc A M B, ← hc.eq, mul_assoc M A B, mul_assoc M M]

variable {ι : Type*} (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ)

theorem test_words :
    test p s z q n = (2 : ℂ)⁻¹ • ∑ b : Bool, ∑ i ∈ s,
      (z i : ℂ) • scalarWord p n (orient b (q i)) 1 := by
  simp only [test, hermPoly, orderedPoly, star_sum, star_smul, Complex.star_def,
    Complex.conj_ofReal, star_ordered_product, Fintype.sum_bool, orient, ite_true,
    Bool.false_eq_true, ite_false, scalarWord, pow_one, mul_smul_comm, mul_add, Finset.mul_sum]
  rw [add_comm]

theorem test_square_words :
    test p s z q n ^ 2 = (4 : ℂ)⁻¹ • ∑ b : Bool, ∑ b' : Bool, ∑ i ∈ s, ∑ j ∈ s,
      ((z i : ℂ) * (z j : ℂ)) • scalarWord p n (orient b (q i) ++ orient b' (q j)) 2 := by
  rw [sq, test_words, smul_mul_assoc, mul_smul_comm, smul_smul,
    show (2 : ℂ)⁻¹ * 2⁻¹ = 4⁻¹ by norm_num]
  congr 1
  rw [Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, scalarWord_mul]

/-- Exact current pairing. The current stays to the left of every word. -/
theorem pointValue_eq :
    pointValue (fun b w u => observe p b (scalarWord p n w u)) s z q =
      ringExpect p (RingWindow.total .spin n * test p s z q n) := by
  change _ = observe p true (test p s z q n)
  rw [test_words]
  simp only [pointValue, observe_smul, observe_sum]

/-- Exact second moment, retaining both independent orientation choices. -/
theorem squareValue_eq :
    squareValue (fun b w u => observe p b (scalarWord p n w u)) s z q =
      ringExpect p (test p s z q n ^ 2) := by
  have he : ringExpect p (test p s z q n ^ 2) = observe p false (test p s z q n ^ 2) := by
    simp [observe, insertCurrent]
  rw [he, test_square_words]
  simp only [squareValue, observe_smul, observe_sum]

/-- Simultaneous static errors for all admissible polynomials and all
larger moment-cost parameters. The estimate needs only zero field. -/
theorem poly_estimate (hh : p.h = 0) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ N : ℕ, ∀ (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) [NeZero n], 6 ≤ n →
        ‖ringExpect p (RingWindow.total .spin n * test p s z q n) -
          pointValue (projected p n) s z q‖ ≤
          momentCost C N * ((2*n : ℕ) : ℝ)^(-1/2 : ℝ) ∧
        ‖ringExpect p (test p s z q n ^ 2) - squareValue (projected p n) s z q‖ ≤
          momentCost C N * ((2*n : ℕ) : ℝ)^(-1/2 : ℝ) := by
  obtain ⟨C₀, h₀, h⟩ := path_estimate p hh
  refine ⟨C₀, h₀, ?_⟩
  intro C hC N s z q ha n inst hn
  rw [← pointValue_eq, ← squareValue_eq]
  exact values_error ha (by unfold momentCost; positivity) (h C hC N n hn)

end Hubbard.RingSeries

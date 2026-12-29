module

public import Hubbard.TraceExpansionBlocks

/-!
# Ordered Euler products of the lifted systems

The last block of the three-level system at `a` equals the last block
at zero plus `a` times the last block of the four-level system. Both
identities hold before taking limits, with no exceptional samples.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica.Expansion
open TraceBrownian Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem advance (a : ℝ) (L R H J : Matrix ι ι ℂ) :
    (1 + a • L + a^2 • R) * base a H J =
      1 + a • (L + H) + a^2 • (J + L * (H + a • J) + R * base a H J) := by
  simp only [base,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
  module

private theorem prod2 (a : ℝ) (J : Matrix ι ι ℂ) {m : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    let A := (List.ofFn fun i => lift2 a (H i) J).prod
    A 0 0 = 1 ∧ A 0 1 = ∑ i, H i ∧
      (List.ofFn fun i => base a (H i) J).prod = 1 + a • (∑ i, H i) + a^2 • A 0 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h₀,h₁,h⟩ := ih (fun i => H i.castSucc)
    dsimp only
    rw [List.ofFn_succ',List.prod_concat,List.ofFn_succ',List.prod_concat,Fin.sum_univ_castSucc]
    simp only [Matrix.mul_apply,Fin.sum_univ_three,h₀,h₁,h]
    simp [lift2,advance]
    exact add_comm _ _

private theorem advance_compare (a c : ℝ) (hc : c = 0 ∨ c = a)
    (X L R T H J : Matrix ι ι ℂ) :
    X * J + L * (H + c • J) + (R + c • T) * base c H J =
      X * J + L * H + R + c • (L * J + R * (H + a • J) + T * base a H J) := by
  rcases hc with rfl|rfl
  · simp [base]
  simp only [base,add_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm]
  module

/-- Folding the last two columns with coefficients `1,c` gives the
three-level product for either `c = 0` or `c = a`. -/
private theorem compare_products (a c : ℝ) (hc : c = 0 ∨ c = a)
    (J : Matrix ι ι ℂ) {m : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    let A := (List.ofFn fun i => lift2 c (H i) J).prod
    let B := (List.ofFn fun i => lift3 a (H i) J).prod
    A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 + c • B 0 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h₀,h₁,h⟩ := ih (fun i => H i.castSucc)
    dsimp only
    rw [List.ofFn_succ',List.prod_concat,List.ofFn_succ',List.prod_concat]
    simp only [Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four,h₀,h₁,h]
    simp [lift2,lift3,-smul_add]
    apply advance_compare a c hc

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

theorem euler_expansion (a : ℝ) (N : ℕ) (ω : Ω) :
    E (a^2 • D) (fun i => a • V i) N ω =
      1 + a • (∑ t, linear V (inc N t ω)) +
        a^2 • ((pack 3).symm (E (remD D a) (remV V a) N ω) 0 2) := by
  rw [E,E,P,P,map_list_prod,List.map_ofFn]
  simp only [Function.comp_def,scaled_step,step2]
  exact (prod2 a ((N:ℝ)⁻¹ • D) (fun t => linear V (inc N t ω))).2.2

theorem euler_remainder (a : ℝ) (N : ℕ) (ω : Ω) :
    (pack 3).symm (E (remD D a) (remV V a) N ω) 0 2 =
      (pack 3).symm (E (remD D 0) (remV V 0) N ω) 0 2 +
        a • ((pack 4).symm (E (rem3D D a) (rem3V V a) N ω) 0 3) := by
  let H := fun t => linear V (inc N t ω)
  let J := (N:ℝ)⁻¹ • D
  have h₀ := (compare_products a 0 (.inl rfl) J H).2.2
  rw [zero_smul,add_zero] at h₀
  simp only [E,P,map_list_prod,List.map_ofFn,Function.comp_def,step2,step3]
  rw [h₀]
  exact (compare_products a a (.inr rfl) J H).2.2

end Hubbard.TraceReplica.Expansion

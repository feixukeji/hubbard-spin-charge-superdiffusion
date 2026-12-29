module

public import Hubbard.RingPathSum
public import Hubbard.RingShapeCost

/-! # A uniform approximation by ordered block sums for all trace products -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked Real

variable (p : Model) {n : ℕ} [NeZero n]

def blockValue (p : Model) (n : ℕ) [NeZero n] (b : Bool) (s : List ℕ) (u : ℕ) :=
  ((shapes s u).map (approxShape p n b)).sum

private theorem sum_estimate {T : Multiset Shape} (b : Bool) {M : ℝ}
    (h : ∀ x ∈ T, ‖observe p b (sumShape p n x) - approxShape p n b x‖ ≤ M) :
    ‖observe p b (T.map (sumShape p n)).sum - (T.map (approxShape p n b)).sum‖ ≤ T.card * M := by
  induction T using Multiset.induction_on with
  | empty => simp [observe,ringExpect,Thermal.gibbs]
  | cons x T ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,observe_add,
      add_sub_add_comm,add_comm (_ * M) M]
    exact (norm_add_le ..).trans (add_le_add (h x (Multiset.mem_cons_self ..))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)))

theorem list_length_le {s : List ℕ} (hs : ∀ k ∈ s, 0 < k) : s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk,ht⟩ := List.forall_mem_cons.mp hs
    rw [List.length_cons,List.sum_cons]
    have := ih ht
    omega

theorem count_le {s : List ℕ} (hs : ∀ k ∈ s, 0 < k) (u : ℕ) :
    (2:ℝ)^s.length * 200^s.sum ≤ 400^(u+s.sum) := by
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 400)
    (Nat.le_add_left s.sum u))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (list_length_le hs)) (by positivity : (0:ℝ) ≤ 200^s.sum)).trans_eq ?_
  rw [← mul_pow]; norm_num

def pathsCost (p : Model) (C : ℝ) (D : ℕ) :=
  32 * (400:ℝ)^D * obsCost p (bound p) D + 400^D * exp (C*((D:ℝ)+1)^2)

theorem raw_error (hh : p.h = 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) [NeZero n], 6 ≤ n → ∀ (b : Bool) (s : List ℕ) (u : ℕ),
      (∀ k ∈ s, 0 < k) → 0 < u+s.sum →
      ‖observe p b (spinCoeff n^u * rawProduct p n s) - blockValue p n b s u‖ ≤
        pathsCost p C (u+s.sum) * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  obtain ⟨C,hC,hcost⟩ := shape_cost p
  refine ⟨C,hC,?_⟩
  intro n inst hn b s u hs hd
  let D := u+s.sum
  let L : ℝ := ((2*n:ℕ):ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (by omega : 1 ≤ 2*n)
  have hc := count_le hs u
  have hc' : ((shapes s u).card:ℝ) ≤ 400^D := by
    refine le_trans ?_ hc
    exact_mod_cast shapes_count s u
  have hterm (x) (hx : x ∈ shapes s u) :
      ‖observe p b (sumShape p n x) - approxShape p n b x‖ ≤
        exp (C*((D:ℝ)+1)^2) * L^(-1/2:ℝ) := by
    obtain ⟨hv,_,he⟩ := shape_info s u hx
    have h := shape_error p hh hn b hv (he.symm ▸ hd)
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hcost _ _ ((length_le_size hv).trans_eq he))
      (by positivity))
  have hshift := observe_shift p b (n:Fin (2*n)) (spinCoeff n ^ u * intervalProduct p 0 s)
  rw [map_mul,map_pow,shift_spinCoeff,shift_intervalProduct,← shapes_sum] at hshift
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (observe p b (spinCoeff n ^ u * intervalProduct p 0 s)) _).trans ?_
  rw [pathsCost,add_mul]
  refine add_le_add ((open_error p hh hn u b s hs).trans ?_) ?_
  · rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (obsCost_pos ..).le)
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
      (mul_nonneg (by positivity) (obsCost_pos ..).le)
  · rw [← hshift,mul_assoc]
    exact (sum_estimate p b hterm).trans (mul_le_mul_of_nonneg_right hc' (by positivity))

def scalarWord (p : Model) (n : ℕ) [NeZero n] (s : List ℕ) (u : ℕ) :=
  Gaussian.normalizedSpin p (2*n)^u * (s.map (fun k => X p (2*n) k)).prod

def projected (p : Model) (n : ℕ) [NeZero n] (b : Bool) (s : List ℕ) (u : ℕ) :=
  χfactor p ^ (u+s.sum) * blockValue p n b s u

theorem scalarWord_eq (s : List ℕ) (u : ℕ) :
    scalarWord p n s u = χfactor p ^ (u+s.sum) • (spinCoeff n^u * rawProduct p n s) := by
  rw [scalarWord,spin_split,smul_pow,product_split,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]

theorem path_estimate (hh : p.h = 0) :
    ∃ C₀ > (0:ℝ), ∀ C ≥ C₀, ∀ (N n : ℕ) [NeZero n], 6 ≤ n →
      ∀ (b : Bool) (s : List ℕ) (u : ℕ),
      (∀ k ∈ s, 0 < k) → 0 < u+s.sum → u+s.sum ≤ 2*N+2 →
      exp (2*(N:ℝ)^2) * ‖observe p b (scalarWord p n s u) - projected p n b s u‖ ≤
        RingTest.momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  obtain ⟨K,hK,he⟩ := raw_error p hh
  obtain ⟨C₀,hC₀,hcost⟩ := total_shape_cost p K hK.le
  refine ⟨C₀,hC₀,?_⟩
  intro C hC N n inst hn b s u hs hd hN
  rw [scalarWord_eq,observe_smul,projected,← mul_sub,norm_mul,norm_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (he n hn b s u hs hd) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcost C hC N _ hN) (by positivity)

end Hubbard.RingSeries

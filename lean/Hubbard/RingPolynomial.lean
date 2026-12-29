module

public import Hubbard.RingMonomial

/-!
# Ordered polynomials and their Hermitian parts

The list attached to a monomial specifies its multiplication order. The
finite indexing set may contain repeated lists and includes the possibility
of a constant term (the empty list).
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingMarked Gaussian RingTest Finset

variable (p : Model) {n : ℕ}

theorem ring_norm_read (X : Chain.Space (2*n)) :
    ‖(RingWindow.read p n).symm X‖ =
      Real.sqrt (RingWindow.partitionRe p n) * ringNorm p X := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold ringNorm; positivity)).mp
  rw [RingWindow.space_norm,LinearEquiv.apply_symm_apply,mul_pow,
    Real.sq_sqrt (RingWindow.partitionRe_pos p n).le]

theorem ring_norm_smul (z : ℂ) (X : Chain.Space (2*n)) :
    ringNorm p (z • X) = ‖z‖ * ringNorm p X := by
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (RingWindow.partitionRe_pos p n)).ne'
  rw [← ring_norm_read,map_smul,norm_smul,ring_norm_read,mul_left_comm]

variable {ι : Type*} (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ)

theorem ring_norm_sum (F : ι → Chain.Space (2*n)) :
    ringNorm p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, ringNorm p (F i) := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (RingWindow.partitionRe_pos p n))
  rw [← ring_norm_read,map_sum,Finset.mul_sum]
  simp_rw [← ring_norm_read]
  exact norm_sum_le .. 

variable [NeZero n]

def orderedPoly (n : ℕ) [NeZero n] :=
  ∑ i ∈ s, (z i:ℂ) • ((q i).map (fun k => X p (2*n) k)).prod

def hermPoly (n : ℕ) [NeZero n] :=
  (2:ℂ)⁻¹ • (orderedPoly p s z q n + star (orderedPoly p s z q n))

def test (n : ℕ) [NeZero n] := normalizedSpin p (2*n) * hermPoly p s z q n

theorem ordered_comm :
    Commute (normalizedSpin p (2*n)) (orderedPoly p s z q n) := by
  rw [Commute,SemiconjBy,orderedPoly,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => ((product_comm p (q i)).smul_right (z i:ℂ)).eq

theorem herm_comm :
    Commute (normalizedSpin p (2*n)) (hermPoly p s z q n) := by
  have h := ordered_comm p (n := n) s z q
  have ht := congrArg star h.eq
  rw [star_mul,star_mul,spin_self] at ht
  exact (h.add_right (show Commute _ _ from ht.symm)).smul_right _

theorem hermPoly_self : star (hermPoly p s z q n) = hermPoly p s z q n := by
  simp [hermPoly,add_comm]

theorem test_self : star (test p s z q n) = test p s z q n := by
  rw [test,star_mul,hermPoly_self,spin_self,(herm_comm p s z q).eq]

def realWord (p : Model) (n : ℕ) [NeZero n] (u : List ℕ) : Chain.Space (2*n) :=
  rawTest p n u + star (rawTest p n u)

def multiplier (p : Model) (z : ℝ) (u : List ℕ) : ℂ :=
  (2:ℂ)⁻¹ * ((z:ℂ) * χfactor p ^ (1+u.sum))

theorem test_eq :
    test p s z q n = ∑ i ∈ s, multiplier p (z i) (q i) • realWord p n (q i) := by
  have he : normalizedSpin p (2*n) * orderedPoly p s z q n =
      ∑ i ∈ s, ((z i:ℂ) * χfactor p ^ (1+(q i).sum)) • rawTest p n (q i) := by
    rw [orderedPoly,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [product_split,spin_split,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
      pow_add,pow_one,rawTest]
    simp only [mul_smul]
  rw [test,hermPoly,mul_smul_comm,mul_add,he]
  have hc : normalizedSpin p (2*n) * star (orderedPoly p s z q n) =
      star (normalizedSpin p (2*n) * orderedPoly p s z q n) := by
    rw [(ordered_comm p s z q).eq,star_mul,spin_self]
  rw [hc,he,star_sum,← sum_add_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [realWord,multiplier,χfactor,star_smul,star_pow,star_inv₀,
    Complex.star_def,Complex.conj_ofReal,mul_smul,smul_add]

theorem test_derivative :
    derivative p (test p s z q n) =
      ∑ i ∈ s, multiplier p (z i) (q i) • derivative p (realWord p n (q i)) := by
  change AuxEnds.deriv (ringH p (2*n)) _ = _
  rw [test_eq,map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

theorem realWord_expansion (hh : p.h = 0) (hu : p.U ≠ 0) (hn : 6 ≤ n)
    (u : List ℕ) (hs : ∀ k ∈ u, 0 < k) :
    Expansion p (bound p) true (1+u.sum) (2*(u.length * 200^u.sum))
      (fun _ : Unit => derivative p (realWord p n u)) := by
  have h := rawTest_expansion p hh hu hn u hs
  rw [two_mul]
  refine (h.add h.star).congr fun _ => ?_
  rw [derivative_star]
  exact (map_add (AuxEnds.deriv (ringH p (2*n))) _ _).symm

end Hubbard.RingSeries

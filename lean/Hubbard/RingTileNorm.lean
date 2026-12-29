module

public import Hubbard.RingTileNormResidual
public import Hubbard.LineTransverse
public import Hubbard.RingClustering

/-!
# Centring of the physical linear tile on the ring

Use conservation of the three total spin components at zero field and
the total spin action on the local bilinear. This works for any ring
length and any chemical potential. See `uniform` for the norm bounds.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingTileNorm
open Fock Spin AuxPhysical AuxSplit AuxRebuild AuxTile AuxHermitian
open Line (Model ringH ringExpect gibbs_lie_of_commute)
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) {L : ℕ}

private theorem total_commutes (hh : p.h = 0) (a : Fin 3) :
    Commute (ringH p L) (M (annihilator (L := L)) Finset.univ a) := by
  have h (s : Spin) : ⁅ringH p L, ∑ z : Fin L, Yangian.S annihilator z s⁆ = 0 := by
    have he : Complex.I • ⁅ringH p L, ∑ z : Fin L, Yangian.S annihilator z s⁆ = 0 := by
      rw [ringH, hh, lie_sum, Finset.smul_sum]
      simp_rw [Yangian.transverse_continuity (car_chain L)]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [Yangian.edgeJ, Finset.sum_sub_distrib]
    exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  rw [commute_iff_lie_eq, M, Finset.sum_apply]
  fin_cases a
  · change ⁅ringH p L, ∑ z : Fin L, (1/2 : ℂ) •
      (Yangian.S annihilator z up + Yangian.S annihilator z down)⁆ = 0
    rw [← Finset.smul_sum, Finset.sum_add_distrib, lie_smul, lie_add, h, h, add_zero, smul_zero]
  · change ⁅ringH p L, ∑ z : Fin L, (-Complex.I/2) •
      (Yangian.S annihilator z up - Yangian.S annihilator z down)⁆ = 0
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, lie_smul, lie_sub, h, h, sub_self, smul_zero]
  · exact (smul_eq_zero.mp ((car_chain L).total_conservation .spin (Chain.ringBonds L)
      p.U p.μ p.h)).resolve_left Complex.I_ne_zero

private theorem expect_smul (z : ℂ) (X : Chain.Space L) :
    ringExpect p (z • X) = z * ringExpect p X := by
  simp only [ringExpect, Thermal.gibbs, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem spin_zero (hh : p.h = 0) (x : Fin L) (a : Fin 3) :
    ringExpect p (S annihilator x a) = 0 := by
  have rot : Rotates (M annihilator Finset.univ) (S annihilator x) :=
    M_rotates_bilinear (car_chain L) (Finset.mem_univ x) (Finset.mem_univ x)
  have he : ⁅M (annihilator (L := L)) Finset.univ (nextAxis a), S annihilator x (prevAxis a)⁆ =
      Complex.I • S annihilator x a := by
    refine (rot (nextAxis a) (prevAxis a)).trans ?_
    fin_cases a <;> rfl
  have h := gibbs_lie_of_commute (total_commutes (L := L) p hh (nextAxis a))
    p.β (S annihilator x (prevAxis a))
  rw [he] at h
  change ringExpect p (Complex.I • S annihilator x a) = 0 at h
  rw [expect_smul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

private theorem expect_aux (X : Vec (Chain.Space L)) (h : ∀ a, ringExpect p (X a) = 0)
    (i j : Fin 2) : ringExpect p (aux X i j) = 0 := by
  have ha (u v : Chain.Space L) : ringExpect p (u+v) = ringExpect p u + ringExpect p v := by
    simp only [ringExpect, Thermal.gibbs, mul_add, Matrix.trace_add, add_div]
  have hn (u : Chain.Space L) : ringExpect p (-u) = -ringExpect p u := by
    simp only [ringExpect, Thermal.gibbs, mul_neg, Matrix.trace_neg, neg_div]
  fin_cases i <;> fin_cases j <;>
    simp [aux, twiceAux, sub_eq_add_neg, ha, hn, expect_smul, h]

theorem W'_single_expect (hh : p.h = 0) (U : ℝ) (B : Finset ℕ) (x : Fin L) (i j : Fin 2) :
    ringExpect p (W' (L := L) annihilator U B x.val (x.val+1) 1 i j) = 0 := by
  rw [W'_single_one]
  exact expect_aux p _ (spin_zero p hh x) i j

/-- Every entry of the degree-one tile is centred, for any retained bonds. -/
theorem W'_one_expect (hh : p.h = 0) (U : ℝ) (B : Finset ℕ) (l r : ℕ) (i j : Fin 2) :
    ringExpect p (W' (L := L) annihilator U B l r 1 i j) = 0 := by
  have hz : ringExpect p (0 : Chain.Space L) = 0 := by simp [ringExpect, Thermal.gibbs]
  by_cases he : r ≤ l
  · rw [W'_empty _ _ _ he, Matrix.zero_apply, hz]
  by_cases hs : r = l+1
  · subst r
    by_cases hi : l < L
    · exact W'_single_expect p hh U B (⟨l,hi⟩ : Fin L) i j
    · have hem : sites L l (l+1) = ∅ := by
        ext x
        simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [W', ite_eq_left (by decide), W_single, intervalT, T, M, hem, Finset.sum_empty,
        map_zero, herm_zero, Matrix.zero_apply, hz]
  · rw [W'_short U B (car_chain L) (by omega), Matrix.zero_apply, hz]

end Hubbard.RingTileNorm

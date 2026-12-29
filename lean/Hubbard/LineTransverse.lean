module

public import Hubbard.LineThreePoint
public import Hubbard.YangianCAR

/-!
# Transverse observables on the infinite Hubbard chain

A spin-changing bilinear has nonzero longitudinal spin weight. Conservation
of total longitudinal spin therefore forces its expectation to vanish in
every finite Gibbs state, and then in the full thermodynamic limit.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Yangian
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

theorem spin_weight {ι A : Type*} [Fintype ι] [Ring A] [StarRing A] [Algebra ℂ A]
    {c : ι → Spin → A} (h : CAR c) (i j : ι) (s : Spin) :
    ⁅∑ z, density c .spin z, E c i s j (opp s)⁆ =
      if s = up then E c i s j (opp s) else - E c i s j (opp s) := by
  classical
  have hn (x : ι) (u : Spin) : num c x u = E c x u x u := rfl
  cases s <;> simp only [density,spinZ,hn,sum_lie,smul_lie,sub_lie,E_lie h,opp,
    and_true,and_false,ite_false,reduceCtorEq,ite_true,Finset.sum_sub_distrib,
    ← Finset.smul_sum, Fintype.sum_ite_eq', Finset.sum_const_zero]
  all_goals module

end Hubbard.Yangian

namespace Hubbard.Line
open Fock Spin Yangian CARTrace
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model)

theorem gibbs_lie_of_commute {N : Type*} [Fintype N] [DecidableEq N]
    {K Z : Matrix N N ℂ} (h : Commute K Z) (β : ℝ) (X : Matrix N N ℂ) :
    Thermal.gibbs β K ⁅Z,X⁆ = 0 := by
  have hc : Commute (Thermal.boltzmann β K) Z := (h.smul_left _).exp_left
  rw [Thermal.gibbs,Ring.lie_def,mul_sub,Matrix.trace_sub,← mul_assoc,hc.eq,
    mul_assoc Z,Matrix.trace_mul_comm Z, ← mul_assoc _ X Z,sub_self,zero_div]

theorem finite_transverse {L : ℕ} (i j : Fin L) (s : Spin) :
    Thermal.gibbs p.β (Chain.H L p.U p.μ p.h)
      (E annihilator i s j (opp s)) = 0 := by
  have hc : Commute (Chain.H L p.U p.μ p.h) (∑ z, density annihilator .spin z) := by
    rw [commute_iff_lie_eq,Chain.H]
    exact (smul_eq_zero.mp ((car_chain L).total_conservation .spin
      (Chain.openBonds L) p.U p.μ p.h)).resolve_left Complex.I_ne_zero
  have h := gibbs_lie_of_commute hc p.β (E annihilator i s j (opp s))
  rw [spin_weight (car_chain L)] at h
  split at h
  · exact h
  · simpa [Thermal.gibbs] using h

@[simp] theorem state_transverse (x y : ℤ) (s : Spin) :
    state p (E annihilate x s y (opp s)) = 0 := by
  rw [E,annihilate,annihilate, ← ofQuasi_star, ← ofQuasi_mul]
  refine tendsto_nhds_unique (Quasi.tendsto_state p _) (tendsto_const_nhds.congr ?_)
  intro n
  rw [finite,expect,H_full]
  exact (finite_transverse p (site n x) (site n y) s).symm

@[simp] theorem state_S (x : ℤ) (s : Spin) :
    state p (S annihilate x s) = 0 := state_transverse p x x s

@[simp] theorem state_J (x y : ℤ) (s : Spin) :
    state p (J annihilate x y s) = 0 := by
  rw [J, map_smul, map_sub, state_transverse, state_transverse, sub_zero, smul_zero]

theorem norm_annihilate_le (x : ℤ) (s : Spin) : ‖annihilate x s‖ ≤ 1 := by
  rw [← boxEmbed_site (mem_box_natAbs x),norm_boxEmbed]
  exact norm_annihilator ..

theorem norm_E_le (x y : ℤ) (s t : Spin) : ‖E annihilate x s y t‖ ≤ 1 := by
  rw [E]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact (mul_le_mul (norm_annihilate_le x s) (norm_annihilate_le y t)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem norm_S_le (x : ℤ) (s : Spin) : ‖S annihilate x s‖ ≤ 1 := norm_E_le ..

theorem norm_J_le (x y : ℤ) (s : Spin) : ‖J annihilate x y s‖ ≤ 2 := by
  rw [J,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_E_le ..) (norm_E_le ..)).trans_eq (by norm_num))

theorem E_even {x y : ℤ} {U : Set ℤ} (hx : x ∈ U) (hy : y ∈ U) (s t : Spin) :
    E annihilate x s y t ∈ evenAlg annihilate U :=
  StarAlgebra.subset_adjoin ℂ _
    ⟨_,⟨x,hx,s,Or.inr rfl⟩,_,⟨y,hy,t,Or.inl rfl⟩,rfl⟩

theorem S_even (x : ℤ) (s : Spin) :
    S annihilate x s ∈ evenAlg annihilate (around x 1) := by
  unfold S
  apply E_even <;> simp only [around, Set.mem_Icc] <;> omega

theorem J_even (x : ℤ) (s : Spin) :
    J annihilate x (x+1) s ∈ evenAlg annihilate (around x 1) := by
  have h : x ∈ around x 1 := by simp only [around, Set.mem_Icc]; omega
  have h' : x+1 ∈ around x 1 := by simp only [around, Set.mem_Icc]; omega
  exact (evenAlg annihilate _).smul_mem (sub_mem (E_even h h' s (opp s)) (E_even h' h s (opp s))) _

@[simp] theorem translate_S (x y : ℤ) (s : Spin) :
    translate y (S annihilate x s) = S annihilate (x+y) s := by
  rw [S,E,map_mul,map_star,translate_annihilate,translate_annihilate]
  rfl

@[simp] theorem translate_J (x y z : ℤ) (s : Spin) :
    translate z (J annihilate x y s) = J annihilate (x+z) (y+z) s := by
  simp only [J,E,map_smul,map_sub,map_mul,map_star,translate_annihilate]

end Hubbard.Line
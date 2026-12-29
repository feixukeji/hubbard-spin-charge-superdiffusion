module

public import Hubbard.YangianCAR

/-!
# Local cancellation of the Hubbard interaction

Normal ordering identifies the two ladder terms with the commutator of
the on-site interaction and the longitudinal spin current. We also
prove that each on-site interaction commutes with the transverse spin.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {c : ι → Spin → A} {x y : ι} {I : Finset ι}

omit [StarRing A] [Algebra ℂ A] in
private lemma one_lie (X : A) : ⁅(1:A), X⁆ = 0 := by simp [Ring.lie_def]

theorem interaction_hop [DecidableEq ι] (h : CAR c) (z x y : ι) (s : Spin) :
    ⁅interaction c z, hop c x y s⁆ =
      (if z = x then (num c z (opp s) - (1/2 : ℂ) • (1:A)) * hop c x y s else 0) -
      (if z = y then (num c z (opp s) - (1/2 : ℂ) • (1:A)) * hop c x y s else 0) := by
  have hc : Commute (num c z (opp s) - (1/2 : ℂ) • (1:A)) (hop c x y s) := by
    rw [commute_iff_lie_eq, sub_lie, smul_lie, one_lie, h.num_hop]
    simp
  cases s <;>
    simp [interaction, product_lie, sub_lie, smul_lie, one_lie, h.num_hop, opp] at hc ⊢
  all_goals split_ifs <;> simp [hc.eq]

theorem sum_interaction_hop (h : CAR c) (hx : x ∈ I) (hy : y ∈ I) (s : Spin) :
    ⁅∑ z ∈ I, interaction c z, hop c x y s⁆ =
      (num c x (opp s) - num c y (opp s)) * hop c x y s := by
  classical
  rw [sum_lie]
  simp_rw [interaction_hop h, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' _ x, Finset.sum_ite_eq' _ y, ite_eq_left hx,
    ite_eq_left hy, ← sub_mul, sub_sub_sub_cancel_right]

lemma i_flux (B : A) (s : Spin) (x y : ι) :
    Complex.I • ⁅B, flux c x y s⁆ =
      (1/2 : ℂ) • (⁅B, hop c x y s⁆ - ⁅B, hop c y x s⁆) := by
  rw [flux, lie_smul, lie_sub, smul_smul, ← mul_div_assoc, mul_neg, Complex.I_mul_I,
    neg_neg]

private lemma A3_ladders (c : ι → Spin → A) (x y : ι) :
    A3 c x y =
      (1/2 : ℂ) • (Complex.I • (S c x up * J c x y (opp up) -
        J c x y up * S c y (opp up)) - Complex.I •
        (S c x down * J c x y (opp down) - J c x y down * S c y (opp down))) := by
  unfold A3 cross opp
  module

/-- The interaction part of (dj), valid for every finite set containing
both endpoints. -/
theorem interaction_dj (h : CAR c) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    Complex.I • ⁅∑ z ∈ I, interaction c z, spinCurrent c x y⁆ = -A3 c x y := by
  rw [spinCurrent, lie_sub, smul_sub, i_flux, i_flux, A3_ladders,
    normal_order h up hxy, normal_order h down hxy]
  simp only [sum_interaction_hop h hx hy, sum_interaction_hop h hy hx, opp, sub_mul]
  module

/-- Total longitudinal spin and total charge commute with each hopping bilinear. -/
theorem sum_density_hop (h : CAR c) (hx : x ∈ I) (hy : y ∈ I) (q : Channel) (s : Spin) :
    ⁅∑ z ∈ I, density c q z, hop c x y s⁆ = 0 := by
  classical
  have hn (t : Spin) : ⁅∑ z ∈ I, num c z t, hop c x y s⁆ = 0 := by
    rw [sum_lie]
    by_cases hts : t = s
    · simp [h.num_hop, hts, hx, hy, Finset.sum_sub_distrib]
    · simp [h.num_hop, hts]
  have ho : ⁅∑ _z ∈ I, (1:A), hop c x y s⁆ = 0 := by rw [sum_lie]; simp [one_lie]
  cases q <;> simp only [density, spinZ, charge, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, smul_lie, sub_lie, add_lie, hn, ho, sub_zero, add_zero, smul_zero]

theorem sum_density_current (h : CAR c) (hx : x ∈ I) (hy : y ∈ I) (q : Channel) :
    ⁅∑ z ∈ I, density c q z, spinCurrent c x y⁆ = 0 := by
  simp only [spinCurrent, flux, lie_sub, lie_smul, sum_density_hop h hx hy,
    sum_density_hop h hy hx, sub_zero, smul_zero]

private lemma aba (h : CAR c) (x : ι) (s : Spin) : c x s * star (c x s) * c x s = c x s := by
  have h0 : c x s * c x s = 0 := by
    have he := congrArg (fun a => (1/2 : ℂ) • a) (h.aa x s x s)
    simpa only [anti, ← two_smul ℂ, smul_smul, show (1/2:ℂ)*2 = 1 by norm_num,
      one_smul, smul_zero] using he
  rw [eq_sub_of_add_eq (h.diag x s), sub_mul, one_mul, mul_assoc, h0, mul_zero, sub_zero]

theorem num_S_left (h : CAR c) (x : ι) (s : Spin) :
    num c x s * S c x s = S c x s := by
  have he := congrArg star (aba h x s)
  simp only [star_mul, star_star, ← mul_assoc] at he
  rw [num, hop, S, E, ← mul_assoc, he]

theorem num_S_right (h : CAR c) (x : ι) (s : Spin) :
    S c x s * num c x (opp s) = S c x s := by
  rw [num, hop, S, E, mul_assoc, ← mul_assoc (c x (opp s)), aba h]

omit [Algebra ℂ A] in
theorem num_S [DecidableEq ι] (h : CAR c) (z x : ι) (r s : Spin) :
    ⁅num c z r, S c x s⁆ =
      (if z = x ∧ r = s then S c x s else 0) -
      (if z = x ∧ r = opp s then S c x s else 0) := by
  rw [S, E, lie_product, h.num_create, h.num_annihilate]
  split_ifs <;> simp_all [sub_eq_add_neg]

theorem charge_S (h : CAR c) (z x : ι) (s : Spin) :
    ⁅charge c z, S c x s⁆ = 0 := by
  classical
  by_cases hz : z = x <;> cases s <;>
    simp [charge, smul_lie, sub_lie, add_lie, one_lie, num_S h, hz, opp]

theorem interaction_order (h : CAR c) (z : ι) (s : Spin) :
    interaction c z =
      (num c z s - (1/2 : ℂ) • (1:A)) * (num c z (opp s) - (1/2 : ℂ) • (1:A)) := by
  classical
  cases s
  · rfl
  · have he : Commute (num c z up) (num c z down) := by
      rw [commute_iff_lie_eq, show num c z down = hop c z z down from rfl, h.num_hop]
      simp
    exact ((he.sub_left ((Commute.one_left _).smul_left (1/2:ℂ))).sub_right
      ((Commute.one_right _).smul_right (1/2:ℂ))).eq

theorem interaction_S (h : CAR c) (z x : ι) (s : Spin) :
    ⁅interaction c z, S c x s⁆ = 0 := by
  classical
  rw [interaction_order h z s, product_lie]
  by_cases hz : z = x
  · subst z
    simp only [sub_lie, smul_lie, one_lie, smul_zero, sub_zero, num_S h, opp_ne, ne_opp, and_false,
      ite_false, and_self, ite_true, zero_sub, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, num_S_left h, num_S_right h, mul_one, one_mul, neg_add_cancel]
  · simp [sub_lie, smul_lie, one_lie, num_S h, hz]

end Hubbard.Yangian

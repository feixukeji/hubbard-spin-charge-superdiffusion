module

public import Hubbard.CubicFarSplit
public import Hubbard.CubicOrderedBound

/-!
# Pair contraction bounds after Taylor expansion

All three Taylor profiles are estimated in their actual spin and current
directions. The two end points of the current bond are excluded on the
support of the retained coefficients.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m n : ℕ} {u ℓ D M Q : ℝ} {f : Profile m}

def cutCost := let C := gevreyCutoff_bound.choose; C^3 * (4*C)

theorem cutCost_nonneg : 0 ≤ cutCost := by
  have hc := zero_le_one.trans gevreyCutoff_bound.choose_spec.1
  unfold cutCost
  positivity

theorem phiTriple_deriv_le (hℓ : 1 ≤ ℓ) (x : Triple) :
    |partialAt 0 (phiTriple ℓ) x| ≤ cutCost := by
  let C := gevreyCutoff_bound.choose
  have hc : 1 ≤ C := gevreyCutoff_bound.choose_spec.1
  have h := (phiTriple_jetBound hc gevreyCutoff_bound.choose_spec.2
    (zero_lt_one.trans_le hℓ)).bound [0] x
  have h' : |partialAt 0 (phiTriple ℓ) x| ≤ cutCost * ℓ⁻¹ := by
    simp only [jet_cons,jet_nil,List.length_cons,List.length_nil,Nat.zero_add,Nat.factorial_one,
      Nat.cast_one,pow_one,one_pow,mul_one] at h
    refine h.trans_eq ?_
    change C^3 * (4*(C*ℓ⁻¹)) = C^3 * (4*C) * ℓ⁻¹
    ring
  exact h'.trans (mul_le_of_le_one_right cutCost_nonneg (inv_le_one_of_one_le₀ hℓ))

theorem newOff_value (hℓ : 1 ≤ ℓ) (hf : GridBound none f M)
    (hq : GridBound none (partialAt none f) Q) (t : OldSites m) (x y z : ℤ) :
    ‖newOff ℓ f t x y z‖ ≤ cutCost*M + Q := by
  have h : 0 ≤ cutCost*M + Q := add_nonneg (mul_nonneg cutCost_nonneg hf.nonneg) hq.nonneg
  unfold newOff offWeight
  split
  · rwa [norm_zero]
  have hs : ‖sign x y‖ ≤ 1 := by unfold sign; split_ifs <;> simp
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ?_
  rw [leading]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,slice,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (phiTriple_deriv_le hℓ _) (hf.value _) (abs_nonneg _) cutCost_nonneg
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/3:ℂ)‖ ≤ 1)).trans
      (unpacked_value hq.value ..)

theorem restore_newOff (hh : p.h = 0) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hn : (n:ℝ) ≤ u) (hℓ : 1 ≤ ℓ) (hf : GridBound none f M)
    (hq : GridBound none (partialAt none f) Q) (b : Axis) (a : Fin m → Axis) :
    ‖relSum D ℓ (retain u (newOff ℓ f)) (fun x y z => attach p b a none (jsTriple hh z x y)) -
      relSum D ℓ (retain u (newOff ℓ f))
        (fun x y z => attach p b a none (JSOp x y * spinAxis .y z))‖ ≤
          farTotal p m (farRadius D ℓ) n * (cutCost*M+Q) := by
  have he := relSum_agree (G := retain u (newOff ℓ f)) D ℓ
    (fun x y z => attach p b a none (jsSpin z x y))
    (fun x y z => attach p b a none (JSOp x y * spinAxis .y z)) (by
      intro r s t h
      obtain ⟨_,_,hs,hs',he⟩ := retain_separated hu h
      rw [jsSpin_product hs (by simpa using hs') he])
  rw [← he]
  refine js_far_sum hh hD (le_farRadius D ℓ)
    (add_nonneg (mul_nonneg cutCost_nonneg hf.nonneg) hq.nonneg) ?_ ?_ b a none
  · exact fun r s t => (retain_le _ _ _ _ _ _).trans (newOff_value hℓ hf hq t 0 r s)
  · intro r s t h
    obtain ⟨hr,hr',_⟩ := retain_separated hu h
    exact ⟨hr,hr',hn.trans (by
      simpa using (retain_support (zero_lt_one.trans_le hu) h).2.le)⟩

theorem restore_newLast (hh : p.h = 0) (hu : 1 ≤ u) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :
    relSum D ℓ (retain u (newLast ℓ f)) (fun x y z => attach p b a none (lastTriple hh y z x)) =
      relSum D ℓ (retain u (newLast ℓ f))
        (fun x y z => attach p b a none (COp y z * currentAxis .y x)) := by
  apply relSum_agree
  intro r s t h
  obtain ⟨hr,hr',hs,hs',_⟩ := retain_separated hu h
  have hlt : r < s := by
    by_contra he
    exact (retain_support (zero_lt_one.trans_le hu) h).1 (ite_eq_right he)
  rw [lastTriple_eq hh hlt,crossCurrent_product hr (by simpa using hr') hs (by simpa using hs')]

theorem restore_oldLeading (hh : p.h = 0) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hn : (n:ℝ) ≤ u) (ℓ : ℝ) (i : Fin m) (hq : GridBound none (partialAt (some i) f) Q)
    (b : Axis) (a : Fin m → Axis) :
    ‖relSum D ℓ (retain u (oldLeading ℓ f i))
        (fun x y z => attach p b a (some i) (spinTriple hh x y z)) -
      relSum D ℓ (retain u (oldLeading ℓ f i))
        (fun x y z => attach p b a (some i) (COp x y * spinAxis .y z))‖ ≤
          farTotal p m (farRadius D ℓ) n * Q :=
  restore_spin hh hD hu hn hq.value ℓ b a (some i)

end Hubbard.Line.Cubic

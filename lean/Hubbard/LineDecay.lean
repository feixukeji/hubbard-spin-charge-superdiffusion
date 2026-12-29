module

public import Hubbard.LineModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponentially localized observables

The class used here is closed under products. In particular it contains
the noncommutative products of a local density with the imaginary-time
evolution of another one. This is useful for the KMS response identities.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open CARTrace

variable (p : Model) {a b : ChainAlg} {X : Family}

def ExpLocal (a : ChainAlg) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∃ u ∈ alg annihilate (box (m+r) : Set ℤ),
    ‖a-u‖ ≤ C * decayFactor p ^ r

theorem Local.expLocal (hx : Local X) : ExpLocal p (ofQuasi hx.quasi) := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m,0,le_rfl,fun r => ⟨_,(hm.mono (Nat.le_add_right m r)).mem_alg, ?_⟩⟩
  rw [sub_self, norm_zero, zero_mul]

theorem Local.expLocal_orbit (hx : Local X) (z : ℂ) : ExpLocal p (localOrbit p hx z) := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m+1, localBound p m X ‖z‖, localBound_nonneg .., fun r => ?_⟩
  obtain ⟨b, hb, hd, _⟩ := hm.approx_localOrbit p r (le_refl ‖z‖)
  exact ⟨b, by rw [show m+1+r = m+r+1 by omega]; exact hb, hd⟩

namespace ExpLocal

variable {p}

theorem adjoint (ha : ExpLocal p a) : ExpLocal p (star a) := by
  obtain ⟨m,C,hC,h⟩ := ha
  refine ⟨m,C,hC,fun r => ?_⟩
  obtain ⟨u,hu,hd⟩ := h r
  exact ⟨_,star_mem hu,by rw [← star_sub, norm_star]; exact hd⟩

theorem bounded_pair (ha : ExpLocal p a) (hb : ExpLocal p b) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      ∃ u ∈ alg annihilate (box (m+r) : Set ℤ),
      ∃ v ∈ alg annihilate (box (m+r) : Set ℤ),
        ‖a-u‖ ≤ C * decayFactor p ^ r ∧ ‖b-v‖ ≤ C * decayFactor p ^ r ∧
        ‖u‖ ≤ C ∧ ‖v‖ ≤ C ∧ ‖a‖ ≤ C ∧ ‖b‖ ≤ C := by
  obtain ⟨m,A,hA,h⟩ := ha
  obtain ⟨n,B,hB,h'⟩ := hb
  let C := A + B + ‖a‖ + ‖b‖
  refine ⟨m+n,C,by unfold C; positivity,fun r => ?_⟩
  obtain ⟨u,hu,hd⟩ := h r
  obtain ⟨v,hv,he⟩ := h' r
  have hg : 0 ≤ decayFactor p ^ r := pow_nonneg (decayFactor_pos p).le _
  have hg' : decayFactor p ^ r ≤ 1 :=
    pow_le_one₀ (decayFactor_pos p).le (decayFactor_lt_one p).le
  have ha := (norm_le_norm_sub_add u a)
  have hb := (norm_le_norm_sub_add v b)
  rw [norm_sub_rev] at ha hb
  refine ⟨u,alg_mono (Finset.coe_subset.mpr (box_mono (by omega))) hu,
    v,alg_mono (Finset.coe_subset.mpr (box_mono (by omega))) hv,
    hd.trans (mul_le_mul_of_nonneg_right ?_ hg),
    he.trans (mul_le_mul_of_nonneg_right ?_ hg), ?_, ?_, ?_, ?_⟩ <;>
    unfold C <;> linarith [norm_nonneg a, norm_nonneg b,
      mul_le_of_le_one_right hA hg', mul_le_of_le_one_right hB hg']

theorem sub (ha : ExpLocal p a) (hb : ExpLocal p b) : ExpLocal p (a-b) := by
  obtain ⟨m,C,hC,h⟩ := ha.bounded_pair hb
  refine ⟨m,C+C,by positivity,fun r => ?_⟩
  obtain ⟨u,hu,v,hv,hd,he,_⟩ := h r
  refine ⟨_,sub_mem hu hv,?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hd he)

theorem mul (ha : ExpLocal p a) (hb : ExpLocal p b) : ExpLocal p (a*b) := by
  obtain ⟨m,C,hC,h⟩ := ha.bounded_pair hb
  refine ⟨m,2*C^2,by positivity,fun r => ?_⟩
  obtain ⟨u,hu,v,hv,hd,he,h₁,_,_,h₂⟩ := h r
  refine ⟨_,mul_mem hu hv,?_⟩
  rw [show a*b-u*v = (a-u)*b + u*(b-v) by rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  exact (norm_add_le_of_le (norm_mul_le_of_le hd h₂) (norm_mul_le_of_le h₁ he)).trans
    (le_of_eq (by ring))

/-- Split the available clearance among both truncations and the gap. -/
theorem cluster (ha : ExpLocal p a) (hb : ExpLocal p b) :
    ∃ C : ℝ, ∀ x : ℤ, ‖pairAt p a b x‖ ≤ C * Real.exp (-(xi p / 2) * |(x:ℝ)|) := by
  obtain ⟨m,C,hC,h⟩ := ha.bounded_pair hb
  refine ⟨6*C^2 * Real.exp (((m:ℝ)+2) * xi p), fun x => ?_⟩
  let r := (x.natAbs - 2*m)/3
  obtain ⟨u,hu,v,hv,hd,he,h₁,h₂,_,h₃⟩ := h r
  have hgap : r = 0 ∨ m+r+(m+r)+r ≤ x.natAbs := by unfold r; omega
  have hs : ‖pairAt p u v x‖ ≤ decayFactor p ^ r * (2*C*C) := by
    refine (chainCov_translate_cluster p (star_mem hu) hv x r hgap).trans ?_
    rw [norm_star]
    exact mul_le_mul (rate_pow_le p r)
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂ (norm_nonneg _) (by positivity))
      (by positivity) (pow_nonneg (decayFactor_pos p).le _)
  have hl : ‖pairAt p (a-u) b x‖ ≤ 2 * (C * decayFactor p ^ r) * C := by
    refine (norm_chainCov_le ..).trans ?_
    rw [norm_star, norm_translate]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) h₃ (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans hd))
  have hr : ‖pairAt p u (b-v) x‖ ≤ 2*C * (C * decayFactor p ^ r) := by
    refine (norm_chainCov_le ..).trans ?_
    rw [norm_star, norm_translate]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) he (norm_nonneg _) (by positivity)
  have heq : pairAt p a b x = pairAt p (a-u) b x + (pairAt p u (b-v) x + pairAt p u v x) := by
    rw [← pairAt_add_right, sub_add_cancel, ← pairAt_add_left, sub_add_cancel]
  have hexp : decayFactor p ^ r ≤ Real.exp (((m:ℝ)+2) * xi p) *
      Real.exp (-(xi p / 2) * |(x:ℝ)|) := by
    have hh : x.natAbs ≤ 4*r + 2*m + 4 := by unfold r; omega
    have hh' : |(x:ℝ)| ≤ 4*(r:ℝ) + 2*m + 4 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hh
    rw [← Real.exp_add]
    calc
      _ = Real.exp ((r:ℝ)*Real.log (decayFactor p)) := by
        rw [Real.exp_nat_mul, Real.exp_log (decayFactor_pos p)]
      _ ≤ _ := by
        rw [Real.exp_le_exp, show Real.log (decayFactor p) = -2 * xi p by unfold xi; ring]
        linarith [mul_le_mul_of_nonneg_left hh' (xi_pos p).le]
  rw [heq]
  refine (norm_add_le_of_le hl (norm_add_le_of_le hr hs)).trans ?_
  rw [mul_assoc (6*C^2)]
  exact (le_of_eq (by ring : 2 * (C * decayFactor p ^ r) * C +
    (2*C * (C * decayFactor p ^ r) + decayFactor p ^ r * (2*C*C)) =
    6*C^2 * decayFactor p ^ r)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))

theorem summable (ha : ExpLocal p a) (hb : ExpLocal p b) : Summable (pairAt p a b) := by
  obtain ⟨C,h⟩ := ha.cluster hb
  exact Summable.of_norm_bounded
    ((summable_exp_int (half_pos (xi_pos p))).mul_left C) h

end ExpLocal
end Hubbard.Line

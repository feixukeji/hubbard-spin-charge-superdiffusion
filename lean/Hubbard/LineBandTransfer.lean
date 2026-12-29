module

public import Hubbard.LineBandApprox

/-!
# Stability of the connected four-point remainder in operator norm
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line

variable (p : Model) {A B U V : ChainAlg} {M δ : ℝ}

theorem pairAt_bound_of_le {x y : ℝ} (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ y) (z : ℤ) :
    ‖pairAt p A B z‖ ≤ 2*x*y := by
  refine (norm_chainCov_le ..).trans ?_
  rw [norm_star,norm_translate]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans ha))

theorem pairAt_change (hb : ‖B‖ ≤ M) (hu : ‖U‖ ≤ M)
    (ha : ‖A-U‖ ≤ δ) (hv : ‖B-V‖ ≤ δ) (z : ℤ) :
    ‖pairAt p A B z - pairAt p U V z‖ ≤ 4*M*δ := by
  have he : pairAt p A B z - pairAt p U V z =
      pairAt p (A-U) B z + pairAt p U (B-V) z := by
    rw [sub_eq_iff_eq_add, add_assoc, ← pairAt_add_right, sub_add_cancel,
      ← pairAt_add_left, sub_add_cancel]
  rw [he]
  exact (norm_add_le_of_le (pairAt_bound_of_le p ha hb z)
    (pairAt_bound_of_le p hu hv z)).trans_eq (by ring)

theorem product_change {E : Type*} [NormedRing E] {A B U V : E}
    (hb : ‖B‖ ≤ M) (hu : ‖U‖ ≤ M) (ha : ‖A-U‖ ≤ δ) (hv : ‖B-V‖ ≤ δ) :
    ‖A*B - U*V‖ ≤ 2*M*δ := by
  rw [show A*B - U*V = (A-U)*B + U*(B-V) by rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (norm_add_le_of_le (norm_mul_le_of_le ha hb)
    (norm_mul_le_of_le hu hv)).trans_eq (by ring)

theorem four_change (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) (hu : ‖U‖ ≤ M) (hv : ‖V‖ ≤ M)
    (he : ‖A-U‖ ≤ M*δ) (hf : ‖B-V‖ ≤ M*δ) (r s z : ℤ) :
    ‖(pairAt p (A * translate r B) (A * translate s B) z -
      pairAt p A A z * pairAt p B B (z+s-r)) -
     (pairAt p (U * translate r V) (U * translate s V) z -
      pairAt p U U z * pairAt p V V (z+s-r))‖ ≤ δ * (24 * M^4) := by
  have hp (i) : ‖A * translate i B - U * translate i V‖ ≤ 2*M*(M*δ) :=
    product_change (by rw [norm_translate]; exact hb) hu he (by rw [← map_sub,norm_translate]; exact hf)
  have h₁ := pairAt_change p
    (norm_mul_le_of_le ha (show ‖translate s B‖ ≤ M by rw [norm_translate]; exact hb))
    (norm_mul_le_of_le hu (show ‖translate r V‖ ≤ M by rw [norm_translate]; exact hv))
    (hp r) (hp s) z
  have h₂ := product_change (pairAt_bound_of_le p hb hb (z+s-r))
    (pairAt_bound_of_le p hu hu z) (pairAt_change p ha hu he he z)
    (pairAt_change p hb hv hf hf (z+s-r))
  rw [sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end Hubbard.Line
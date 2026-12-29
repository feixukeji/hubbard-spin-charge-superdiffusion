module

public import Hubbard.RingPlace
public import Hubbard.RingAnchorOrder

/-!
# Integrating the ordered positions of singletons and spin pairs

For a fixed grouping the total mass of each two-spin block is restricted
to positive displacements precisely when the spins belong to one trace.
Every permissible order of the blocks has the same leading volume.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.Line.RingPlace
open RingAnchor RingMixed Finset

variable {n k p : ℕ} [NeZero n] (row width : Fin k → ℕ) (g : Fin k → Fin p)
  (w : Fin p → Fin (2*n) → ℂ)

open Classical in
def mask (f : Fin k → Fin (2*n)) : ℂ := if Fits row width f then 1 else 0

open Classical in
def mass (b : Fin p) : ℂ :=
  ∑ u, if Repeated row g b → 0 < coord u then w b u else 0

open Classical in
def orders : ℂ :=
  ∑ σ : Equiv.Perm (Fin p), if Ordered row (σ.symm ∘ g) then (1:ℂ) else 0

def placements : ℂ :=
  ∑ r : Fin p → Fin (2*n), (∏ b, w b (r b)) *
    ∑ x : Fin p → Fin (2*n), mask row width (positions g r x)

def massCost (b : Fin p) := ∑ u, (1 + (margin u:ℝ)) * ‖w b u‖

omit [NeZero n] in
theorem orders_le : ‖orders row g‖ ≤ (p.factorial:ℝ) := by
  classical
  unfold orders
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin p), (1:ℝ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp [Fintype.card_perm]

theorem mass_le (b : Fin p) : ‖mass row g w b‖ ≤ massCost w b := by
  unfold mass massCost
  refine (norm_sum_le ..).trans (sum_le_sum fun u _ => ?_)
  split
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  · rw [norm_zero]; positivity

open Classical in
theorem placements_error (hp : 1 ≤ p) {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hg : ∀ b, (∑ i with g i = b, q i) = 2) (h₁ : ∀ i, q i = 1 → width i = 1)
    (hw : ∀ i, width i ≤ 6) :
    ‖placements row width g w -
      (∏ b, mass row g w b) * (((2*n:ℕ):ℂ)^p / p.factorial * orders row g)‖ ≤
        2 * (p:ℝ) * (p+2) * ((2*n:ℕ):ℝ)^(p-1) * ∏ b, massCost w b := by
  let P (r : Fin p → Fin (2*n)) := ∀ b, Repeated row g b → 0 < coord (r b)
  let F := fun (r x : Fin p → Fin (2*n)) => mask row width (positions g r x)
  let G := fun (r : Fin p → Fin (2*n)) (σ : Equiv.Perm (Fin p)) =>
    if Ordered row (σ.symm ∘ g) ∧ P r then (1:ℂ) else 0
  let V := ((2*n:ℕ):ℂ)^p / p.factorial
  have hF (r x) : ‖F r x‖ ≤ 1 := by unfold F mask; split <;> simp
  have hG (r σ) : ‖G r σ‖ ≤ 1 := by unfold G; split <;> simp
  have he (r : Fin p → Fin (2*n)) (σ : Equiv.Perm (Fin p))
      (x : Fin p → Fin (2*n)) (hx : x ∈ Good (2*n) ((margin ∘ r) ∘ σ)) :
      F r (x ∘ σ.symm) = G r σ := by
    simp only [F,mask,G,P,fits_iff hq hg h₁ hw hx]
  have h := weighted_error (L := 2*n) (NeZero.pos (2*n)) hp (fun _ => margin) w F G hF hG he
  have hd : (∏ b, mass row g w b) * (V * orders row g) =
      ∑ r : Fin p → Fin (2*n), (∏ b, w b (r b)) * (V * ∑ σ, G r σ) := by
    unfold mass
    rw [Fintype.prod_sum (fun b u => if Repeated row g b → 0 < coord u then w b u else 0),
      Finset.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Fintype.prod_ite_zero]
    by_cases hr : P r
    · rw [ite_eq_left hr]
      simp only [G,hr,and_true,orders]
    rw [ite_eq_right hr]
    simp [G,hr]
  rw [hd,placements,← sum_sub_distrib]
  simp only [← mul_sub]
  exact (norm_sum_le ..).trans h

end Hubbard.Line.RingPlace

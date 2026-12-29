module

public import Hubbard.AuxEndpointInterval

/-!
# Endpoint coefficients and the derivative before rebuilding

The singleton coefficients are supported in degrees two and three. A
two-site coefficient is supported only in degree three. Each boundary
coefficient is projected to its physical Hermitian part.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxEndpoint
open AuxSplit AuxTile AuxPhysical AuxHermitian AuxEnds AuxRebuild

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {L l r : ℕ}
  (c : Fin L → Spin → A) (U : ℝ)

def siteTwo (i : ℕ) := (U : ℂ)⁻¹ • aux (spinAt c i)
def siteThree (i : ℕ) := (U : ℂ)⁻¹ • (aux (spinAt c i) ^ 2)
def bondLeft (i : ℕ) := (2 * Complex.I * (U : ℂ)^2)⁻¹ • aux (contactL c i)
def bondRight (i : ℕ) := (2 * Complex.I * (U : ℂ)^2)⁻¹ • aux (contactR c i)

/-- The Hermitian left boundary sequence `A` on `[l,r)`. -/
def left (l r k : ℕ) : Mat A :=
  if r ≤ L then
    match k with
    | 2 => if r = l+1 then herm (siteTwo c U l) else 0
    | 3 => (if r = l+1 then herm (siteThree c U l) else 0) +
           (if r = l+2 then herm (bondLeft c U l) else 0)
    | _ => 0
  else 0

/-- The Hermitian right boundary sequence `B` on `[l,r)`, including its sign. -/
def right (l r k : ℕ) : Mat A :=
  if r ≤ L then
    match k with
    | 2 => if r = l+1 then -herm (siteTwo c U l) else 0
    | 3 => (if r = l+1 then -herm (siteThree c U l) else 0) +
           (if r = l+2 then -herm (bondRight c U l) else 0)
    | _ => 0
  else 0

theorem left_empty (h : r ≤ l) (k : ℕ) : left c U l r k = 0 := by
  unfold left
  split
  · split <;> simp [show r ≠ l+1 by omega, show r ≠ l+2 by omega]
  · rfl

theorem right_empty (h : r ≤ l) (k : ℕ) : right c U l r k = 0 := by
  unfold right
  split
  · split <;> simp [show r ≠ l+1 by omega, show r ≠ l+2 by omega]
  · rfl

theorem left_self (l : ℕ) : left c U l l = 0 := funext (left_empty c U le_rfl)
theorem right_self (l : ℕ) : right c U l l = 0 := funext (right_empty c U le_rfl)

@[simp] theorem left_zero (l r : ℕ) : left c U l r 0 = 0 := by simp [left]
@[simp] theorem left_one (l r : ℕ) : left c U l r 1 = 0 := by simp [left]
@[simp] theorem right_zero (l r : ℕ) : right c U l r 0 = 0 := by simp [right]
@[simp] theorem right_one (l r : ℕ) : right c U l r 1 = 0 := by simp [right]

variable {c U}

theorem deriv_one (hc : CAR c) (U μ : ℝ) (hl : l < r) (hr : r ≤ L) :
    matrixDeriv (ham c U μ l r) (intervalT c U (Finset.range L) l r 1) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = l+(n+1) := ⟨r-l-1, by omega⟩
  rw [ham_slice c U μ hr, T_slice c U hr]
  exact DT_one (hc.reindex (shift hr)) U μ

theorem deriv_two (hc : CAR c) (hU : U ≠ 0) (μ : ℝ) (hl : l < r) (hr : r ≤ L) :
    matrixDeriv (ham c U μ l r) (intervalT c U (Finset.range L) l r 2) =
      siteTwo c U l - siteTwo c U (r-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = l+(n+1) := ⟨r-l-1, by omega⟩
  have hs : spinAt c l = S (slice c hr) 0 := spinAt_val c (shift hr 0)
  have ht : spinAt c (l+(n+1)-1) = S (slice c hr) (Fin.last n) :=
    spinAt_val c (shift hr (Fin.last n))
  rw [ham_slice c U μ hr, T_slice c U hr, siteTwo, siteTwo, hs, ht, ← smul_sub]
  exact DT_two (hc.reindex (shift hr)) hU μ

theorem deriv_three (hc : CAR c) (hU : U ≠ 0) (μ : ℝ) (hl : l < r) (hr : r ≤ L) :
    matrixDeriv (ham c U μ l r) (intervalT c U (Finset.range L) l r 3) =
      siteThree c U l - siteThree c U (r-1) +
      (siteTwo c U l * aux (M c (sites L (l+1) r)) -
       aux (M c (sites L l (r-1))) * siteTwo c U (r-1)) +
      (if l+2 ≤ r then bondLeft c U l - bondRight c U (r-2) else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = l+(n+1) := ⟨r-l-1, by omega⟩
  have hs : spinAt c l = S (slice c hr) 0 := spinAt_val c (shift hr 0)
  have ht : spinAt c (l+(n+1)-1) = S (slice c hr) (Fin.last n) :=
    spinAt_val c (shift hr (Fin.last n))
  have hcar : CAR (slice c hr) := hc.reindex (shift hr)
  rw [ham_slice c U μ hr, T_slice c U hr]
  change D (slice c hr) U μ (openT (slice c hr) U 3) = _
  rw [DT_three hcar hU, total_slice, ← hs, ← ht, total_left c hl hr, total_right c hl hr,
    contacts_slice]
  unfold siteThree siteTwo bondLeft bondRight
  split <;> simp only [map_sub, map_zero, smul_zero, smul_sub, smul_mul_assoc, mul_smul_comm]

end Hubbard.AuxEndpoint

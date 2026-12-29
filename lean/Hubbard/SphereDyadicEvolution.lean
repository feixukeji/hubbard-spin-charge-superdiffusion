module

public import Hubbard.SphereDyadicWeights

/-!
# The pair correction for centered logarithmic stretches

Multiplying two direction coordinates gives a decay drift and a common
noise contraction. The weight cancels the decay rate to leave precisely
the negative quadratic variation of the centered sum, including the
diagonal pairs.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere.Dyadic
open Finset MeasureTheory

variable {k : ℕ}

def dirs (u : Row) (x : State (Fin k)) (i : Fin k) := dir i u x

def total (r : Fin k → ℝ) (u : Row) : Field (Fin k) := fun x => ∑ i, centered r i u x

def amplitude (n : Fin k → Direction) : Direction := ∑ i, (1/2 : ℝ) • n i

def contraction (n m : Direction) := ∑ a, inner3 (column n a) (column m a)

def pairNoise (a b : ℝ) (n m : Direction) :=
  a • projectedNoise n m + b • projectedNoise m n

def correction (r : Fin k → ℝ) (n : Fin k → Direction) :=
  ∑ i, ∑ l, weight (r i) (r l) * inner3 (n i) (n l)

def remaining (r : Fin k → ℝ) (n : Fin k → Direction) :=
  ∑ i, ∑ l, kernel (r i) (r l) * contraction (n i) (n l)

def velocity (r : Fin k → ℝ) (n : Fin k → Direction) : Direction :=
  ∑ i, ∑ l, weight (r i) (r l) • pairNoise (r i) (r l) (n i) (n l)

theorem inner_sum_left (v : Fin k → Direction) (x : Direction) :
    inner3 (∑ i, v i) x = ∑ i, inner3 (v i) x := by
  simp only [inner3, Finset.sum_apply, Finset.sum_mul]
  rw [sum_comm]

theorem inner_sum_right (x : Direction) (v : Fin k → Direction) :
    inner3 x (∑ i, v i) = ∑ i, inner3 x (v i) := by
  rw [inner3_comm, inner_sum_left]
  exact sum_congr rfl fun _ _ => inner3_comm ..

theorem evolves_total (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) {u : Row} (hu : u ≠ 0) :
    Evolves r (total r u) (fun x => amplitude (dirs u x)) (fun _ => 0) := by
  have h := Evolves.sum univ fun i _ => evolves_centered r i hu (hr i).ne'
  simp only [sum_const_zero] at h
  exact h

theorem total_zero (r : Fin k → ℝ) {u : Row} (hu : sqLen u = 1) :
    total r u (fun _ => 1, 0, 0) = 0 := by
  simp [total, centered, lengthLog, row, logLen, hu]

private theorem evolves_pair (r : Fin k → ℝ) {u : Row} (hu : u ≠ 0) (i l : Fin k) :
    Evolves r (fun x => inner3 (dir i u x) (dir l u x))
      (fun x => pairNoise (r i) (r l) (dir i u x) (dir l u x))
      (fun x => -2*(r i^2 + r l^2)*inner3 (dir i u x) (dir l u x) +
        (r i*r l)*contraction (dir i u x) (dir l u x)) := by
  have h := Evolves.sum univ fun a _ => (evolves_dir r i hu a).mul (evolves_dir r l hu a)
  refine h.replace ?_ ?_
  · intro t _
    refine ae_of_all _ fun ω => ?_
    rw [pairNoise, projectedNoise, projectedNoise, Finset.smul_sum, Finset.smul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => congrArg₂ (· + ·) (smul_comm ..) (smul_comm ..)
  · intro t _
    refine ae_of_all _ fun ω => ?_
    simp only [inner3_smul_left, inner3_smul_right]
    conv_rhs => rw [inner3, contraction, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

private theorem cancel_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    weight a b * (-2*(a^2+b^2)*x + (a*b)*y) =
      kernel a b * y - (1/2)*((1/2)*x) := by
  have hp : 0 < a^2+b^2 := by positivity
  unfold kernel weight
  field_simp
  ring

private theorem weighted_pair (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    {u : Row} (hu : u ≠ 0) (i l : Fin k) :
    Evolves r (fun x => weight (r i) (r l) * inner3 (dir i u x) (dir l u x))
      (fun x => weight (r i) (r l) • pairNoise (r i) (r l) (dir i u x) (dir l u x))
      (fun x => kernel (r i) (r l) * contraction (dir i u x) (dir l u x) -
        inner3 ((1/2 : ℝ) • dir i u x) ((1/2 : ℝ) • dir l u x)) := by
  refine ((evolves_pair r hu i l).const_mul (weight (r i) (r l))).replace
    (fun _ _ => ae_of_all _ fun _ => rfl) ?_
  intro t _
  refine ae_of_all _ fun ω => ?_
  rw [inner3_smul_left, inner3_smul_right]
  exact cancel_rate (hr i) (hr l) _ _

theorem amplitude_self (n : Fin k → Direction) :
    inner3 (amplitude n) (amplitude n) =
      ∑ i, ∑ l, inner3 ((1/2 : ℝ) • n i) ((1/2 : ℝ) • n l) := by
  unfold amplitude
  rw [inner_sum_left]
  exact sum_congr rfl fun _ _ => inner_sum_right ..

theorem evolves_correction (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) {u : Row} (hu : u ≠ 0) :
    Evolves r (fun x => correction r (dirs u x)) (fun x => velocity r (dirs u x))
      (fun x => remaining r (dirs u x) -
        inner3 (amplitude (dirs u x)) (amplitude (dirs u x))) := by
  have h := Evolves.sum univ fun i _ => Evolves.sum univ fun l _ => weighted_pair r hr hu i l
  simp only [sum_sub_distrib] at h
  simp only [amplitude_self, correction, velocity, remaining, dirs]
  exact h

end Hubbard.Sphere.Dyadic

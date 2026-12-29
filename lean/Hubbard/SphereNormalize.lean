module

public import Hubbard.SphereEvolution

/-! # Normalizing the row increment -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Hubbard.Sphere
open TraceBrownian

def column (n : Direction) (k : Fin 3) : Direction := fun j => rowNoise n j k
def firstNum (u : Row) (k : Fin 3) : Direction :=
  fun j => RowCalc.linear (sqLen u) (blochNum u) j k

theorem column_inner {n : Direction} (hn : unit n) (i j : Fin 3) :
    inner3 (column n i) (column n j) = 2 * ((if i=j then 1 else 0) - n i * n j) :=
  rowNoise_covariance hn i j

theorem column_orthogonal {n : Direction} (hn : unit n) (i : Fin 3) :
    inner3 (column n i) n = 0 := by
  simp only [inner3,column,mul_comm (rowNoise n _ i),rowNoise_contract hn]

theorem inner3_add_left (u v w : Direction) :
    inner3 (u+v) w = inner3 u w + inner3 v w := by
  simp [inner3,add_mul,Finset.sum_add_distrib]

variable {u : Row}

theorem num_smul (hu : u ≠ 0) : blochNum u = sqLen u • bloch u :=
  funext fun _ => blochNum_eq_mul hu _

theorem firstNum_smul (hu : u ≠ 0) (k : Fin 3) :
    firstNum u k = sqLen u • (column (bloch u) k + bloch u k • bloch u) := by
  funext a
  simp only [firstNum,RowCalc.linear_eq hu,column,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [mul_comm (bloch u a) (bloch u k)]

theorem num_inner (hu : u ≠ 0) : inner3 (blochNum u) (blochNum u) = sqLen u ^ 2 := by
  rw [num_smul hu,inner3_smul_left,inner3_smul_right,inner3_self (unit_bloch hu),mul_one,sq]

theorem firstNum_inner (hu : u ≠ 0) (k : Fin 3) :
    inner3 (firstNum u k) (blochNum u) = sqLen u ^ 2 * bloch u k := by
  rw [firstNum_smul hu,num_smul hu,inner3_smul_left,inner3_smul_right,inner3_add_left,
    column_orthogonal (unit_bloch hu),inner3_smul_left,inner3_self (unit_bloch hu)]
  ring

theorem normalization_noise (hu : u ≠ 0) (k : Fin 3) (r : ℝ) :
    (sqLen u)⁻¹ • r • firstNum u k + blochNum u k • (-(sqLen u)⁻¹^2) • r • blochNum u =
      r • column (bloch u) k := by
  have hp := sqLen_pos hu
  rw [firstNum_smul hu,num_smul hu]
  funext a
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  ring

theorem normalization_drift (hu : u ≠ 0) (k : Fin 3) (r : ℝ) :
    (-(1/2)*r^2*blochNum u k) * (sqLen u)⁻¹ +
      blochNum u k * (inner3 (r • blochNum u) (r • blochNum u) * (sqLen u)⁻¹^3 -
        3/2*r^2*sqLen u * (sqLen u)⁻¹^2) +
      inner3 (r • firstNum u k) ((-(sqLen u)⁻¹^2) • r • blochNum u) =
        -2*r^2*bloch u k := by
  have hp := sqLen_pos hu
  simp only [inner3_smul_left,inner3_smul_right,firstNum_inner hu,num_inner hu,blochNum_eq_mul hu]
  field_simp
  ring

variable {J : Type*} {a : J → Size} {U : J → Ω × Ω → Row} {x : J → Ω → Row} {r : ℝ}

theorem increment_logLen
    (h : Increment a (fun i w => sqLen (U i w)) (fun i w => sqLen (x i w))
      (fun i w => r • blochNum (x i w)) (fun i w => 3/2*r^2*sqLen (x i w)))
    (hx : ∀ i, ∀ᵐ w ∂prob, 0 < sqLen (x i w)) (hF : ∀ i, ∀ᵐ w ∂joint, 0 < sqLen (U i w))
    (hi : AllMoments prob (fun i w => (sqLen (x i w))⁻¹))
    (hj : AllMoments joint (fun i w => (sqLen (U i w))⁻¹)) :
    Increment a (fun i w => logLen (U i w)) (fun i w => logLen (x i w))
      (fun i w => (r/2) • bloch (x i w)) (fun _ _ => r^2/2) := by
  have ht := (h.log hx hF hi hj).scale (1/2)
  refine ht.congr (fun _ => ae_of_all _ fun _ => by simp [logLen,div_eq_inv_mul])
    (fun _ => ae_of_all _ fun _ => by simp [logLen,div_eq_inv_mul]) (fun i => ?_) (fun i => ?_)
  · filter_upwards [hx i] with w hw
    have hu : x i w ≠ 0 := fun he => by simp [he,sqLen] at hw
    rw [num_smul hu,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  filter_upwards [hx i] with w hw
  have hu : x i w ≠ 0 := fun he => by simp [he,sqLen] at hw
  rw [inner3_smul_left,inner3_smul_right,num_inner hu]
  field_simp
  ring

theorem increment_direction (k : Fin 3)
    (h : Increment a (fun i w => sqLen (U i w)) (fun i w => sqLen (x i w))
      (fun i w => r • blochNum (x i w)) (fun i w => 3/2*r^2*sqLen (x i w)))
    (hn : Increment a (fun i w => blochNum (U i w) k) (fun i w => blochNum (x i w) k)
      (fun i w => r • firstNum (x i w) k) (fun i w => -(1/2)*r^2*blochNum (x i w) k))
    (hx : ∀ i, ∀ᵐ w ∂prob, 0 < sqLen (x i w)) (hF : ∀ i, ∀ᵐ w ∂joint, 0 < sqLen (U i w))
    (hi : AllMoments prob (fun i w => (sqLen (x i w))⁻¹))
    (hj : AllMoments joint (fun i w => (sqLen (U i w))⁻¹)) :
    Increment a (fun i w => bloch (U i w) k) (fun i w => bloch (x i w) k)
      (fun i w => r • column (bloch (x i w)) k) (fun i w => -2*r^2*bloch (x i w) k) := by
  have ht := hn.mul (h.inv hx hF hi hj)
  refine ht.congr (fun _ => ae_of_all _ fun _ => by simp only [bloch_eq_div,div_eq_mul_inv])
    (fun _ => ae_of_all _ fun _ => by simp only [bloch_eq_div,div_eq_mul_inv]) (fun i => ?_) (fun i => ?_)
  · filter_upwards [hx i] with w hw
    exact normalization_noise (show x i w ≠ 0 from fun he => by simp [he,sqLen] at hw) k r
  filter_upwards [hx i] with w hw
  exact normalization_drift (show x i w ≠ 0 from fun he => by simp [he,sqLen] at hw) k r

end Hubbard.Sphere

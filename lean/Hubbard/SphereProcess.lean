module

public import Hubbard.SphereRaw
public import Hubbard.SphereGeometry

/-! # The spherical equations for the common Brownian matrix product -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Hubbard.Sphere
open TraceBrownian TraceSystem TraceNodes

variable {ι : Type*} (r : ι → ℝ) (i : ι) {u : Row}

theorem evolves_lengthLog (hu : u ≠ 0) :
    Evolves r (lengthLog i u) (fun x => (r i/2) • dir i u x) (fun _ => r i^2/2) := by
  refine ⟨measurable_lengthLog ..,fun T _ => ?_⟩
  obtain ⟨hc,hx,hF,hi,hj⟩ := row_moments i u r hu T
  let P := fun j : Clock T => row i u ∘ state r (time j)
  let U := fun j : Clock T => row i u ∘ advance r (time j) (delta j)
  have he : U = rowStep scale P (spectralD (target (r i)) 0) (spectralV (target (r i))) :=
    funext fun j => funext (row_advance i u r j)
  refine increment_logLen (x := P) (U := U) (r := r i) ?_ hx hF hi hj
  rw [he]
  exact increment_sqLen scale P (r i) hc

theorem evolves_dir (hu : u ≠ 0) (k : Fin 3) :
    Evolves r (fun x => dir i u x k) (fun x => r i • column (dir i u x) k)
      (fun x => -2*r i^2*dir i u x k) := by
  refine ⟨(measurable_pi_apply k).comp (measurable_dir i u),fun T _ => ?_⟩
  obtain ⟨hc,hx,hF,hi,hj⟩ := row_moments i u r hu T
  let P := fun j : Clock T => row i u ∘ state r (time j)
  let U := fun j : Clock T => row i u ∘ advance r (time j) (delta j)
  have he : U = rowStep scale P (spectralD (target (r i)) 0) (spectralV (target (r i))) :=
    funext fun j => funext (row_advance i u r j)
  refine increment_direction (x := P) (U := U) (r := r i) k ?_ ?_ hx hF hi hj
  · rw [he]
    exact increment_sqLen scale P (r i) hc
  · rw [he]
    exact increment_blochNum scale P (r i) hc k

def centered (u : Row) (x : State ι) := (lengthLog i u x - (r i^2/2)*x.2.2) / r i

theorem evolves_centered (hu : u ≠ 0) (hr : r i ≠ 0) :
    Evolves r (centered r i u) (fun x => (1/2:ℝ) • dir i u x) (fun _ => 0) := by
  have h := ((evolves_lengthLog r i hu).sub
    (Evolves.clock.const_mul (r i^2/2))).const_mul (r i)⁻¹
  simp only [smul_zero,sub_zero,mul_one,sub_self,mul_zero,smul_smul] at h
  rw [show (r i)⁻¹*(r i/2) = 1/2 by field_simp] at h
  unfold centered
  simpa only [div_eq_inv_mul] using h

theorem evolves_projected (hu : u ≠ 0) (v : Direction) :
    Evolves r (fun x => inner3 (dir i u x) v)
      (fun x => r i • projectedNoise (dir i u x) v)
      (fun x => -2*r i^2*inner3 (dir i u x) v) := by
  have h := Evolves.sum Finset.univ fun k _ => (evolves_dir r i hu k).const_mul (v k)
  have he (n : Direction) : ∑ k, v k • r i • column n k = r i • projectedNoise n v := by
    rw [projectedNoise,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm .. 
  have hd (n : Direction) : ∑ k, v k * (-2*r i^2*n k) = -2*r i^2*inner3 n v := by
    rw [inner3,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he,hd] at h
  have hv (n : Direction) : ∑ k, v k * n k = inner3 n v := inner3_comm v n
  simp_rw [hv] at h
  exact h

end Hubbard.Sphere

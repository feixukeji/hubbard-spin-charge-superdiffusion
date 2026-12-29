module

public import Hubbard.SphereObservable

/-! # Euclidean estimates in the three angular coordinates -/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere

theorem inner3_comm (x y : Direction) : inner3 x y = inner3 y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem inner3_add_right (u v w : Direction) :
    inner3 u (v+w) = inner3 u v + inner3 u w := by
  rw [inner3_comm,inner3_add_left,inner3_comm v,inner3_comm w]

theorem inner3_nonneg (u : Direction) : 0 ≤ inner3 u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem inner3_cauchy (x y : Direction) :
    inner3 x y ^ 2 ≤ inner3 x x * inner3 y y := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) x y
  simpa only [inner3,sq] using hs

theorem inner3_bound {x y : Direction} (hx : unit x) (hy : inner3 y y ≤ 1) :
    |inner3 x y| ≤ 1 := by
  have h := inner3_cauchy x y
  rw [inner3_self hx,one_mul] at h
  nlinarith [sq_abs (inner3 x y)]

theorem unit_entry {x : Direction} (hx : unit x) (i : Fin 3) : |x i| ≤ 1 := by
  have h : x i * x i ≤ inner3 x x := Finset.single_le_sum
    (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [inner3_self hx] at h
  nlinarith [sq_abs (x i)]

def transverse (v : Direction) : Direction := ![v 1,-v 0,0]

theorem transverse_norm {v : Direction} (hv : unit v) :
    inner3 (transverse v) (transverse v) ≤ 1 := by
  simp [inner3,Fin.sum_univ_three,transverse]
  unfold unit at hv
  nlinarith [sq_nonneg (v 2)]

theorem transverse_orthogonal (v : Direction) : inner3 (transverse v) v = 0 := by
  simp [inner3,Fin.sum_univ_three,transverse,mul_comm]

def gap (n v : Direction) := (1-inner3 n v)/2

theorem gap_range {n v : Direction} (hn : unit n) (hv : unit v) :
    0 ≤ gap n v ∧ gap n v ≤ 1 := by
  have h := abs_le.mp (inner3_bound hn (inner3_self hv).le)
  unfold gap
  constructor <;> linarith

theorem transverse_bound {n v : Direction} (hn : unit n) (hv : unit v) :
    |inner3 n (transverse v)| ≤ 2 * Real.sqrt (1-gap n v) := by
  have h := inner3_cauchy (n+v) (transverse v)
  rw [inner3_add_left,inner3_comm v,transverse_orthogonal,add_zero] at h
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt (1-gap n v))).mp ?_
  rw [sq_abs,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (gap_range hn hv).2)]
  refine h.trans ((mul_le_of_le_one_right (inner3_nonneg _) (transverse_norm hv)).trans_eq ?_)
  rw [inner3_add_left,inner3_add_right,inner3_add_right,inner3_self hn,inner3_self hv,
    inner3_comm v n,gap]
  ring

def projectedNoise (n v : Direction) := ∑ i, v i • column n i

theorem projectedNoise_pair {n : Direction} (hn : unit n) (v w : Direction) :
    inner3 (projectedNoise n v) (projectedNoise n w) =
      2 * (inner3 v w - inner3 n v * inner3 n w) := by
  have h (i j) := column_inner hn i j
  have hl (f : Fin 3 → Direction) (z : Direction) :
      inner3 (∑ i, f i) z = ∑ i, inner3 (f i) z := by
    simp only [inner3,Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hr (f : Fin 3 → Direction) (z : Direction) :
      inner3 z (∑ i, f i) = ∑ i, inner3 z (f i) := by
    rw [inner3_comm,hl]
    exact Finset.sum_congr rfl fun _ _ => inner3_comm .. 
  simp only [projectedNoise,hl,hr,inner3_smul_left,inner3_smul_right,h]
  simp [inner3,Fin.sum_univ_three]
  ring

end Hubbard.Sphere

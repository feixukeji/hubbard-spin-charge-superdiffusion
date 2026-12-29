module

public import Hubbard.SphereProcess

/-! # Inverse row length and a corrected mixed observable -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sphere
open TraceBrownian TraceSystem TraceReplica

theorem const_on_half_line {g : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have he := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => h x hx) (fun _ _ => le_rfl) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
  simpa [sub_eq_zero] using he

theorem Evolves.affine {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {F : Field ι} {V : State ι → Direction} {c : ℝ}
    (h : Evolves r F V (fun _ => c)) {t : ℝ} (ht : 0 ≤ t) :
    average r F t = F (fun _ => 1,0,0) + t*c := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun y => average r F y - y*c) 0
      (Set.Ici 0) s := by
    have h' := h.derivative (g := fun _ => c) continuousOn_const
      (fun _ _ => by simp [average,measureReal_def]) hs
    simpa using h'.fun_sub (((hasDerivAt_id' s).mul_const c).hasDerivWithinAt)
  have h' := const_on_half_line hd ht
  simpa [average_zero,sub_eq_iff_eq_add] using h'

def invLen {ι : Type*} (i : ι) (u : Row) (x : State ι) := (sqLen (row i u x))⁻¹

theorem evolves_invLen {ι : Type*} (r : ι → ℝ) (i : ι) {u : Row} (hu : u ≠ 0) :
    Evolves r (invLen i u)
      (fun x => (-(sqLen (row i u x))⁻¹^2) • r i • blochNum (row i u x))
      (fun x => -(r i)^2/2 * invLen i u x) := by
  refine ⟨(measurable_sqLen.comp (measurable_row i u)).inv,fun T _ => ?_⟩
  obtain ⟨hc,hx,hF,hi,hj⟩ := row_moments i u r hu T
  let P := fun j : Clock T => row i u ∘ state r (time j)
  let U := fun j : Clock T => row i u ∘ advance r (time j) (delta j)
  have he : U = rowStep scale P (spectralD (TraceNodes.target (r i)) 0) (spectralV (TraceNodes.target (r i))) :=
    funext fun j => funext (row_advance i u r j)
  have hm := increment_sqLen scale P (r i) hc
  rw [← he] at hm
  refine (hm.inv hx hF hi hj).replace (fun _ => ae_of_all _ fun _ => rfl) (fun j => ?_)
  filter_upwards [hx j] with w hw
  change 0 < sqLen (P j w) at hw
  have hn : P j w ≠ 0 := fun h => by simp [h,sqLen] at hw
  change _ = -(r i)^2/2 * (sqLen (P j w))⁻¹
  rw [inner3_smul_left,inner3_smul_right,num_inner hn]
  field_simp
  ring

theorem inverse_mean (r : ℝ) {u : Row} (hu : u ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (sqLen (u ᵥ* flow r t ω))⁻¹ ∂prob) =
      (sqLen u)⁻¹ * Real.exp (-(r^2/2)*t) := by
  let R := fun _ : Unit => r
  let g := average R (invLen () u)
  have h := evolves_invLen R () hu
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt g (-(r^2)/2*g s) (Set.Ici 0) s := by
    refine h.derivative (g := fun x => -(r^2)/2 * g x)
      (continuousOn_const.mul h.continuous) (fun x _ => ?_) hs
    exact integral_const_mul ..
  have hg (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun z => g z * Real.exp (r^2/2*z)) 0 (Set.Ici 0) s := by
    refine ((hd s hs).mul (((hasDerivAt_id' s).const_mul (r^2/2)).exp.hasDerivWithinAt)).congr_deriv ?_
    ring
  have he := const_on_half_line hg ht
  have hz : g 0 = (sqLen u)⁻¹ := by simp [g,average_zero,invLen,row]
  rw [hz,mul_zero,Real.exp_zero,mul_one] at he
  change g t = _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,eq_div_iff (Real.exp_pos _).ne']
  exact he

def e₀ : Row := ![1,0]
theorem e₀_ne : e₀ ≠ 0 := fun h => by simpa [e₀] using congrFun h 0
@[simp] theorem sqLen_e₀ : sqLen e₀ = 1 := by simp [sqLen,e₀]

def stretch (g : AuxSplit.Mat ℂ) := logLen (e₀ ᵥ* g)
def sizeSq (g : AuxSplit.Mat ℂ) := sqLen (e₀ ᵥ* g)

theorem sizeSq_inverse (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (sizeSq (flow r t ω))⁻¹ ∂prob) = Real.exp (-(r^2/2)*t) := by
  simpa only [sizeSq,sqLen_e₀,inv_one,one_mul] using inverse_mean r e₀_ne ht

namespace Mixed
open Evolves (axis3)

def mark : Field Unit := fun x => x.2.1
def clock : Field Unit := fun x => x.2.2
def N (x : State Unit) := dir () e₀ x 2
def L : Field Unit := lengthLog () e₀
def centeredMark : Field Unit := fun x => mark x ^ 2 - clock x
def corrected (r : ℝ) : Field Unit := fun x =>
  centeredMark x * (L x - (r^2/2) * clock x) + (1/(2*r)) * (mark x*N x) -
    (1/(12*r^2)) * N x ^ 2

theorem inner_axis (u : Direction) : inner3 axis3 u = u 2 := by
  simp [inner3,axis3,Fin.sum_univ_three]

theorem axis_column (u : Direction) : inner3 axis3 (column u 2) = 1 - u 2^2 := by
  rw [inner_axis]
  simp [column,rowNoise,noise,sq]
  ring

theorem evolves_centeredMark (r : ℝ) :
    Evolves (fun _ : Unit => r) centeredMark (fun x => (2*mark x) • axis3) (fun _ => 0) := by
  have h := (Evolves.mark (r := fun _ : Unit => r)).sq.sub Evolves.clock
  unfold centeredMark
  simpa [mark,clock,axis3,inner3,Fin.sum_univ_three] using h

theorem evolves_N (r : ℝ) :
    Evolves (fun _ : Unit => r) N (fun x => r • column (dir () e₀ x) 2)
      (fun x => -2*r^2*N x) :=
  evolves_dir _ () e₀_ne 2

theorem evolves_corrected (r : ℝ) (hr : 0 < r) :
    ∃ v, Evolves (fun _ : Unit => r) (corrected r) v (fun _ => 1/3) := by
  let R := fun _ : Unit => r
  have h₁ := (evolves_centeredMark r).mul
    ((evolves_lengthLog R () e₀_ne).sub (Evolves.clock.const_mul (r^2/2)))
  have h₂ := ((Evolves.mark (r := R)).mul (evolves_N r)).const_mul (1/(2*r))
  have h₃ := (evolves_N r).sq.const_mul (1/(12*r^2))
  have h (F : Field Unit) (V : State Unit → Direction) (b : Field Unit)
      (he : Evolves R F V b)
      (hb : ∀ t, 0 ≤ t → ∀ᵐ w ∂prob, b (state R t w) = 1/3) :
      ∃ v, Evolves R F v (fun _ => 1/3) :=
    ⟨V,he.replace (fun _ _ => ae_of_all _ fun _ => rfl) hb⟩
  refine h _ _ _ ((h₁.add h₂).sub h₃) ?_
  intro t ht
  filter_upwards [ae_unit_dir () e₀ R e₀_ne ht] with w hn
  have hcol (v : Direction) : column v 2 2 = 1 - v 2^2 := by
    exact (inner_axis (column v 2)).symm.trans (axis_column v)
  simp only [smul_zero,sub_zero,inner3_smul_left,inner3_smul_right,
    inner_axis,hcol,column_inner hn,ite_true,N,R,mark]
  field_simp
  ring

theorem corrected_mean (r : ℝ) (hr : 0 < r) :
    average (fun _ : Unit => r) (corrected r) 1 = 1/3 - 1/(12*r^2) := by
  obtain ⟨_,h⟩ := evolves_corrected r hr
  rw [h.affine zero_le_one]
  simp [corrected,centeredMark,clock,mark,N,dir,row,bloch,e₀,sqLen]
  ring

end Mixed
end Hubbard.Sphere

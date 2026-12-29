module

public import Hubbard.LineRealization
public import Hubbard.LineExhaustion

/-!
# Physical realization preserves products, adjoints and the Gibbs state

An approximation to the completed algebra need not be a homomorphism
in a particular finite box. All algebraic defects vanish in operator norm
along the full sequence of physical lengths, and the finite Gibbs matrices
evaluate these approximations in the same state for either boundary.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable {X Y : Family}

/-- Uniqueness of reading for all sufficiently large physical lengths. -/
theorem length_eventually {P : (L : ℕ) → Prop}
    (he : ∀ᶠ n in atTop, P (2*n)) (ho : ∀ᶠ n in atTop, P (2*n+1)) :
    ∀ᶠ L in atTop, P L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and ho)
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  have h := hN (L/2) (by omega)
  rcases (show L = 2*(L/2) ∨ L = 2*(L/2)+1 by omega) with e|e
  · exact e.symm ▸ h.1
  · exact e.symm ▸ h.2

namespace InteriorRead
variable (hi : InteriorRead X) (hj : InteriorRead Y)

theorem mul (hi : InteriorRead X) (hj : InteriorRead Y) : InteriorRead (X*Y) := by
  filter_upwards [hi,hj] with n hx hy
  have h := hx.mul hy
  rw [Pi.mul_apply,evenRead_eq h]
  exact h

theorem add (hi : InteriorRead X) (hj : InteriorRead Y) : InteriorRead (X+Y) := by
  filter_upwards [hi,hj] with n hx hy
  have h := hx.add hy
  rw [Pi.add_apply,evenRead_eq h]
  exact h

theorem adjoint (hi : InteriorRead X) : InteriorRead (star X) := by
  filter_upwards [hi] with n hx
  rw [Pi.star_apply,evenRead_eq hx.star]
  exact hx.star

include hi hj in
theorem norm_sub :
    ∀ᶠ L in atTop, ‖readAtLength X L - readAtLength Y L‖ = ‖X (L/2) - Y (L/2)‖ := by
  refine length_eventually ?_ ?_
  · filter_upwards [hi,hj] with n hx hy
    rw [readAtLength_even,readAtLength_even,show 2*n/2 = n by omega]
    exact evenMatches_norm_eq (hx.sub hy)
  · exact Eventually.of_forall fun n => by
      rw [readAtLength_odd,readAtLength_odd,show (2*n+1)/2 = n by omega]

include hi hj in
theorem sub_limit (hx : Quasi X) (hy : Quasi Y) :
    Tendsto (fun L => ‖readAtLength X L - readAtLength Y L‖) atTop
      (𝓝 ‖ofQuasi hx - ofQuasi hy‖) := by
  have ht : Tendsto (fun L : ℕ => L/2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop (2*m)).mono fun n hn => by omega
  rw [← ofQuasi_sub]
  exact ((hx.sub hy).tendsto_norm_ofQuasi.comp ht).congr' ((hi.norm_sub hj).mono fun _ h => h.symm)

include hi hj in
theorem read_mul : ∀ᶠ L in atTop, readAtLength (X*Y) L = readAtLength X L * readAtLength Y L := by
  refine length_eventually ?_ ?_
  · filter_upwards [hi,hj] with n hx hy
    simp only [readAtLength_even, Pi.mul_apply,evenRead_eq (hx.mul hy)]
  · exact Eventually.of_forall fun n => by simp only [readAtLength_odd,Pi.mul_apply]

include hi hj in
theorem read_add : ∀ᶠ L in atTop, readAtLength (X+Y) L = readAtLength X L + readAtLength Y L := by
  refine length_eventually ?_ ?_
  · filter_upwards [hi,hj] with n hx hy
    simp only [readAtLength_even, Pi.add_apply,evenRead_eq (hx.add hy)]
  · exact Eventually.of_forall fun n => by simp only [readAtLength_odd,Pi.add_apply]

include hi in
theorem read_star : ∀ᶠ L in atTop, readAtLength (star X) L = star (readAtLength X L) := by
  refine length_eventually ?_ ?_
  · filter_upwards [hi] with n hx
    simp only [readAtLength_even,Pi.star_apply,evenRead_eq hx.star]
  · exact Eventually.of_forall fun n => by simp only [readAtLength_odd,Pi.star_apply]

include hi in
theorem physicalRead_limit (hx : Quasi X) :
    Tendsto (fun L => ‖physicalRead (ofQuasi hx) L - readAtLength X L‖) atTop (𝓝 0) := by
  simpa only [physicalRead,ofQuasi_realize,sub_self,norm_zero] using
    (realize_interior (ofQuasi hx)).sub_limit hi (realize_quasi _) hx

end InteriorRead

theorem physicalRead_dist (A B : ChainAlg) :
    Tendsto (fun L => ‖physicalRead A L - physicalRead B L‖) atTop (𝓝 ‖A-B‖) := by
  simpa only [physicalRead,ofQuasi_realize] using (realize_interior A).sub_limit
    (realize_interior B) (realize_quasi A) (realize_quasi B)

theorem physicalRead_mul (A B : ChainAlg) :
    Tendsto (fun L => ‖physicalRead (A*B) L - physicalRead A L * physicalRead B L‖)
      atTop (𝓝 0) := by
  have h := ((realize_interior A).mul (realize_interior B)).physicalRead_limit
    ((realize_quasi A).mul (realize_quasi B))
  rw [ofQuasi_mul (realize_quasi A) (realize_quasi B),ofQuasi_realize,ofQuasi_realize] at h
  apply h.congr'
  filter_upwards [(realize_interior A).read_mul (realize_interior B)] with L hL
  rw [hL]
  rfl

theorem physicalRead_add (A B : ChainAlg) :
    Tendsto (fun L => ‖physicalRead (A+B) L - (physicalRead A L + physicalRead B L)‖)
      atTop (𝓝 0) := by
  have h := ((realize_interior A).add (realize_interior B)).physicalRead_limit
    ((realize_quasi A).add (realize_quasi B))
  rw [ofQuasi_add (realize_quasi A) (realize_quasi B),ofQuasi_realize,ofQuasi_realize] at h
  apply h.congr'
  filter_upwards [(realize_interior A).read_add (realize_interior B)] with L hL
  rw [hL]
  rfl

theorem physicalRead_star (A : ChainAlg) :
    Tendsto (fun L => ‖physicalRead (star A) L - star (physicalRead A L)‖) atTop (𝓝 0) := by
  have h := (realize_interior A).adjoint.physicalRead_limit (realize_quasi A).adjoint
  rw [ofQuasi_star (realize_quasi A),ofQuasi_realize] at h
  apply h.congr'
  filter_upwards [(realize_interior A).read_star] with L hL
  rw [hL]
  rfl

variable (p : Model) (periodic : Bool)

theorem Quasi.physical_expectation (hx : Quasi X) (hi : InteriorRead X) :
    Tendsto (fun L => Thermal.gibbs p.β (lengthH p periodic L) (readAtLength X L)) atTop
      (𝓝 (state p (ofQuasi hx))) := by
  have he : ∀ᶠ n in atTop, IsSeam p (evenEnd p periodic n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    cases periodic
    · exact evenOpenSeam_isSeam p hn
    · exact evenSeam_isSeam p hn
  have ho : ∀ᶠ n in atTop, IsSeam p (oddEnd periodic n) := by
    apply Eventually.of_forall
    intro n
    cases periodic
    · exact zero_isSeam p n
    · exact oddSeam_isSeam p n
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine length_eventually ?_ ?_
  · filter_upwards [hi, eventually_gt_atTop (0:ℕ),
      Metric.tendsto_nhds.mp (hx.seam_tendsto p he) ε hε] with n hn hpos htt
    rw [readAtLength_even,(lengthH_even p periodic hpos).gibbs_eq hn (car_chain _)
      ((car_chain _).reindex (addSite _)) _]
    exact htt
  · filter_upwards [Metric.tendsto_nhds.mp (hx.seam_tendsto p ho) ε hε] with n hn
    rw [readAtLength_odd,lengthH_odd]
    exact hn

theorem physical_expectation (A : ChainAlg) :
    Tendsto (fun L => Thermal.gibbs p.β (lengthH p periodic L) (physicalRead A L)) atTop
      (𝓝 (state p A)) := by
  simpa only [physicalRead,ofQuasi_realize] using
    (realize_quasi A).physical_expectation p periodic (realize_interior A)

theorem selected_expectation {S : ℕ → Finset ℤ} (hs : Exhausts S) (A : ChainAlg) :
    Tendsto (fun n => expect p n (S n) (realize A n)) atTop (𝓝 (state p A)) := by
  simpa only [ofQuasi_realize] using (realize_quasi A).exhaustion_limit p hs

end Hubbard.Line

module

public import Hubbard.LineMixing
public import Hubbard.LineAlgebra

/-!
# Thermodynamic limit of the actual open Hubbard Gibbs states

For two boxes, retain the same interior Hamiltonian in both. The two
expectations then agree exactly, by independence of the CAR representation.
Each change to the Hamiltonian is controlled by the distance to the boundary.
No convergent subsequence, boundary hypothesis or small-temperature assumption
is used.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {n m r N b : ℕ} {X Y : Family}

/-- Common complete two-site terms of the interval [-b,b]. -/
def interior (b : ℕ) : Finset ℤ := Finset.Ico (-(b:ℤ)) (b:ℤ)

theorem same_interior (hbn : b ≤ n) (hnm : n ≤ m) :
    Same hnm (H p n (interior b)) (H p m (interior b)) := by
  refine Matches.sum fun i hi => ?_
  rw [interior, Finset.mem_Ico] at hi
  exact same_term hnm (by rw [mem_box]; omega) (by rw [mem_box]; omega) _ _ _

theorem LocalAt.compare_interior (hx : LocalAt r X) (hr : r + N ≤ b) (hb : b ≤ n) :
    ‖finite p X n - expect p n (interior b) (X n)‖ ≤ 4 * ‖X r‖ * rate p ^ N := by
  have hn : r ≤ n := by omega
  rw [hx.norm_eq le_rfl hn]
  refine compare_inside p (l := -(r:ℤ)) (r := r) (by omega)
    (supp_mono ?_ (hx.mem n hn)) ?_
  · intro i hi
    exact mem_box.mp hi
  · intro i hi hi'
    rw [mem_box, interior, Finset.mem_Ico]
    omega

/-- Full-sequence error estimate. Each box has at least N sites of clearance. -/
theorem LocalAt.compare (hx : LocalAt r X) (hn : r + N ≤ n) (hm : n ≤ m) :
    ‖finite p X n - finite p X m‖ ≤ 8 * ‖X r‖ * rate p ^ N := by
  have h₁ := hx.compare_interior p hn le_rfl
  have h₂ := hx.compare_interior p hn hm
  have he : expect p n (interior n) (X n) = expect p m (interior n) (X m) :=
    (same_interior p le_rfl hm).gibbs_eq (hx.same n (by omega) m hm)
      (car_chain _) ((car_chain _).reindex (centre hm)) _
  rw [he] at h₁
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (expect p m (interior n) (X m)) _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem Local.cauchy (hx : Local X) : CauchySeq (finite p X) := by
  obtain ⟨r, hr⟩ := hx
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht := (rate_tendsto p).const_mul (8 * ‖X r‖)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨r+N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  rcases le_total n m with h | h
  · exact (hr.compare p hn h).trans_lt hN
  · rw [norm_sub_rev]
    exact (hr.compare p hm h).trans_lt hN

theorem Quasi.cauchy (hx : Quasi X) : CauchySeq (finite p X) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨Y, hy, h⟩ := hx (ε / 4) (by positivity)
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  obtain ⟨j, hj⟩ := Metric.cauchySeq_iff.mp (hy.cauchy p) (ε / 2) (by positivity)
  have hc (n : ℕ) (hn : k ≤ n) : dist (finite p X n) (finite p Y n) ≤ ε / 4 := by
    rw [dist_eq_norm]
    exact (norm_expect_sub_le p n (box n) _ _).trans (hk n hn)
  refine ⟨max k j, fun n hn m hm => ?_⟩
  have h₁ := hc n (le_of_max_le_left hn)
  have h₂ := hc m (le_of_max_le_left hm)
  rw [dist_comm] at h₂
  have h₃ := hj n (le_of_max_le_right hn) m (le_of_max_le_right hm)
  exact (dist_triangle4 _ (finite p Y n) (finite p Y m) _).trans_lt (by linarith)

/-- The infinite expectation is the limit along *all* centred open boxes. -/
theorem Quasi.tendsto (hx : Quasi X) :
    Tendsto (finite p X) atTop (𝓝 (omega p X)) :=
  (hx.cauchy p).tendsto_limUnder

theorem Local.tendsto (hx : Local X) :
    Tendsto (finite p X) atTop (𝓝 (omega p X)) :=
  hx.quasi.tendsto p

/-- Explicit boundary estimate against the infinite state. -/
theorem LocalAt.error (hx : LocalAt r X) (hn : r+N ≤ n) :
    ‖finite p X n - omega p X‖ ≤ 8 * ‖X r‖ * rate p ^ N := by
  have ht := (Local.tendsto p (X := X) ⟨r, hx⟩)
  exact le_of_tendsto (tendsto_const_nhds.sub ht).norm
    ((eventually_ge_atTop n).mono fun _ hm => hx.compare p hn hm)

theorem norm_omega_le (hx : Quasi X) : ‖omega p X‖ ≤ ‖ofQuasi hx‖ :=
  le_of_tendsto_of_tendsto (hx.tendsto p).norm hx.tendsto_norm_ofQuasi
    (Eventually.of_forall fun n => norm_expect_le p n (box n) _)

theorem omega_congr (hx : Quasi X) (hy : Quasi Y)
    (he : ofQuasi hx = ofQuasi hy) : omega p X = omega p Y := by
  have h := le_of_tendsto_of_tendsto ((hx.tendsto p).sub (hy.tendsto p)).norm
    ((ofQuasi_eq_iff hx hy).mp he)
    (Eventually.of_forall fun n => norm_expect_sub_le p n (box n) _ _)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Hubbard.Line

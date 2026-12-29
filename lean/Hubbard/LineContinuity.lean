module

public import Hubbard.LineCurrent

/-!
# The lattice continuity equation and the absence of a mean equilibrium current

A step-function polarisation isolates one bond in the open Hamiltonian.
Its thermal commutator vanishes by the finite KMS identity. Passing to the
limit gives zero mean current without a reflection symmetry hypothesis.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock

attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (q : Channel) (x : ℤ) {n : ℕ}

theorem site_succ (hx : x ∈ box n) (hy : x+1 ∈ box n) :
    (site n x).val + 1 = (site n (x+1)).val := by
  have h₁ := pos_site hx
  have h₂ := pos_site hy
  unfold pos at h₁ h₂
  omega

private theorem adjacent_mem {L : ℕ} {i j : Fin L} (h : i.val + 1 = j.val) :
    (i,j) ∈ Chain.openBonds L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem bond_as_derivative {L : ℕ} {i j : Fin L} (h : i.val + 1 = j.val) :
    Complex.I • ⁅Chain.H L p.U p.μ p.h,
      polar annihilator q (fun k => if i.val < k.val then 1 else 0)⁆ =
      current annihilator q i j := by
  rw [Chain.H, (car_chain L).polar_derivative, Finset.sum_eq_single_of_mem (i,j)
    (adjacent_mem h)]
  · simp [show i.val < j.val by omega]
  · intro e he hne
    have hh := (Finset.mem_filter.mp he).2
    have hi : e.1.val ≠ i.val := by
      intro hi
      exact hne (Prod.ext (Fin.ext hi) (Fin.ext (by dsimp; omega)))
    simp only [show i.val < e.2.val ↔ i.val < e.1.val by omega, sub_self, zero_smul]

theorem gibbs_commutator {N : Type*} [Fintype N] [DecidableEq N]
    (β : ℝ) (K X : Matrix N N ℂ) :
    Thermal.gibbs β K (Complex.I • ⁅K,X⁆) = 0 := by
  have h := Thermal.gibbs_kms β K K X
  rw [Thermal.imaginaryEvolve_self] at h
  unfold Thermal.gibbs at h
  simp only [Thermal.gibbs, Ring.lie_def, mul_smul_comm, mul_sub, Matrix.trace_smul,
    Matrix.trace_sub, smul_eq_mul, mul_div_assoc, sub_div, h, sub_self]

theorem finite_currentAt (hx : x ∈ box n) (hy : x+1 ∈ box n) :
    finite p (currentAt q x) n = 0 := by
  rw [finite, expect, H_full, currentAt, ← bond_as_derivative p q (site_succ x hx hy)]
  exact gibbs_commutator _ _ _

@[simp] theorem state_currentOp : state p (currentOp q x) = 0 := by
  refine tendsto_nhds_unique ((currentAt_local q x).quasi.tendsto_state p)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop x.natAbs, eventually_ge_atTop (x+1).natAbs] with n hn hm
  exact (finite_currentAt p q x (box_mono hn (mem_box_natAbs _))
    (box_mono hm (mem_box_natAbs _))).symm

/-- Exact continuity on any interior site, before taking the limit. -/
theorem interior_continuity {L : ℕ} {i j k : Fin L}
    (hi : i.val + 1 = j.val) (hk : j.val + 1 = k.val) :
    Complex.I • ⁅Chain.H L p.U p.μ p.h, density annihilator q j⁆ =
      current annihilator q i j - current annihilator q j k := by
  rw [Chain.H, (car_chain L).continuity, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (i,j) (adjacent_mem hi)]
    · simp
    · intro e he hne
      have hh := (Finset.mem_filter.mp he).2
      apply ite_eq_right
      intro he'
      exact hne (Prod.ext (Fin.ext (by dsimp; omega)) he')
  · rw [Finset.sum_eq_single_of_mem (j,k) (adjacent_mem hk)]
    · simp
    · intro e he hne
      have hh := (Finset.mem_filter.mp he).2
      apply ite_eq_right
      intro he'
      exact hne (Prod.ext he' (Fin.ext (by dsimp; omega)))

theorem densityAt_delta (hn : x.natAbs+1 ≤ n) :
    Complex.I • delta p (densityAt q x) n = currentAt q (x-1) n - currentAt q x n := by
  have hx : x ∈ box n := by rw [mem_box]; omega
  have hi : (site n (x-1)).val + 1 = (site n x).val := by
    simpa using site_succ (x-1) (n := n) (by rw [mem_box]; omega) (by simpa using hx)
  have hk := site_succ x hx (by rw [mem_box]; omega)
  rw [delta, H_full, densityAt, dens, currentAt, currentAt, sub_add_cancel]
  exact interior_continuity p q hi hk

theorem densityOp_delta :
    Complex.I • ofQuasi ((densityAt_local q x).delta_local p).quasi =
      currentOp q (x-1) - currentOp q x := by
  rw [currentOp, currentOp, ← ofQuasi_smul, ← ofQuasi_sub]
  exact ofQuasi_congr _ _ ((eventually_ge_atTop (x.natAbs+1)).mono
    fun _ hn => densityAt_delta p q x hn)

theorem densityOp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => flow p s (densityOp q x))
      (flow p t (currentOp q (x-1) - currentOp q x)) t := by
  rw [← densityOp_delta p q x, map_smul]
  exact (densityAt_local q x).hasDerivAt_flow p t

theorem currentOp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => flow p s (currentOp q x))
      (Complex.I • flow p t (ofQuasi ((currentAt_local q x).delta_local p).quasi)) t :=
  (currentAt_local q x).hasDerivAt_flow p t

end Hubbard.Line

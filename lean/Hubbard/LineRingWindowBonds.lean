module

public import Hubbard.RingLiebRobinson
public import Hubbard.RingClustering
public import Hubbard.LineLiebRobinsonIntegral
public import Hubbard.LineRotationTranspose
public import Hubbard.LineTotalCorr
public import Hubbard.LineWard

/-!
# Bond currents on a physical ring of length 2n

The coordinate interval is half-open. Its final bond goes from n-1 to
-n, so the CAR embedding into the odd box never uses the spare site.
Time reversal makes each of these bond currents exactly centered.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable {n r N : ℕ} {x : ℤ} (p : Model) (q : Channel)

def offsets (n : ℕ) := Finset.Ico (-(n:ℤ)) (n:ℤ)

theorem mem_offsets : x ∈ offsets n ↔ -(n:ℤ) ≤ x ∧ x < n := Finset.mem_Ico

theorem card_offsets (n : ℕ) : (offsets n).card = 2*n := by
  rw [offsets,Int.card_Ico]
  omega

def total (q : Channel) (n : ℕ) : Chain.Space (2*n) :=
  ∑ e ∈ Chain.ringBonds (2*n), current annihilator q e.1 e.2

theorem total_self (n : ℕ) : star (total q n) = total q n := by
  unfold total
  rw [star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases q <;> simp only [current,star_spinCurrent,star_chargeCurrent]

theorem ring_self (L : ℕ) : star (ringH p L) = ringH p L :=
  (car_chain L).hamiltonian_selfAdjoint _ _ _ _ _

theorem ring_transpose (L : ℕ) : (ringH p L)ᵀ = ringH p L := by
  simp only [ringH,hamiltonian,Matrix.transpose_neg,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_sum,TimeReversal.bond_transpose,
    Rotation.onsite _ (car_chain L),Matrix.transpose_mul,charge,spinZ,num,
    Matrix.transpose_one,TimeReversal.hop_transpose]

theorem ring_centered {L : ℕ} (i j : Fin L) :
    ringExpect p (current annihilator q i j) = 0 := by
  have hw : (boltzmann p.β (ringH p L))ᵀ = boltzmann p.β (ringH p L) := by
    rw [boltzmann,← Matrix.exp_transpose,Matrix.transpose_smul,ring_transpose]
  have ht (A : Chain.Space L) : ringExpect p Aᵀ = ringExpect p A := by
    rw [ringExpect,ringExpect,gibbs,gibbs,← Matrix.trace_transpose (_ * A),
      Matrix.transpose_mul,hw,Matrix.trace_mul_comm]
  have h := ht (current annihilator q i j)
  rw [TimeReversal.current_transpose,ringExpect,gibbs,mul_neg,Matrix.trace_neg,neg_div] at h
  exact neg_eq_self.mp h

theorem norm_ringCurrent {L : ℕ} (i j : Fin L) :
    ‖current annihilator q i j‖ ≤ 2 := by
  have h (s : Spin) : ‖flux annihilator i j s‖ ≤ 1 := by
    rw [flux,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (norm_hop _ _ _) (norm_hop _ _ _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans (by norm_num)
  cases q
  · exact (norm_sub_le _ _).trans ((add_le_add (h .up) (h .down)).trans (by norm_num))
  · exact (norm_add_le _ _).trans ((add_le_add (h .up) (h .down)).trans (by norm_num))

variable [NeZero n]

def place (n : ℕ) [NeZero n] (x : ℤ) : Fin (2*n) := ((x+n : ℤ) : Fin (2*n))

def bond (q : Channel) (n : ℕ) [NeZero n] (x : ℤ) : Chain.Space (2*n) :=
  current annihilator q (place n x) (place n (x+1))

def lifted (q : Channel) (n : ℕ) [NeZero n] (x : ℤ) : Mat n :=
  current annihilator q (addSite (2*n) (place n x)) (addSite (2*n) (place n (x+1)))

theorem bond_match (x : ℤ) : EvenMatches (bond q n x) (lifted q n x) := by
  let i := place n x
  let j := place n (x+1)
  have h (s : Spin) := ((evenMatch_hop i j s).sub (evenMatch_hop j i s)).smul (-Complex.I / 2)
  cases q
  · exact (h .up).sub (h .down)
  · exact (h .up).add (h .down)

theorem place_pos (hx : x ∈ offsets n) : pos (addSite (2*n) (place n x)) = x := by
  rw [mem_offsets] at hx
  change (↑(place n x).val : ℤ) - n = x
  rw [place,Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_of_nonneg (by omega)]
  omega

theorem place_pos_end (n : ℕ) [NeZero n] :
    pos (addSite (2*n) (place n n)) = -(n:ℤ) := by
  have he : place n n = 0 := by
    rw [place,show (n:ℤ)+n = ((2*n:ℕ) : ℤ) by omega,Int.cast_natCast,Fin.natCast_self]
  rw [he]
  change (0:ℤ)-n = _
  exact zero_sub _

theorem place_site (hx : x ∈ offsets n) :
    addSite (2*n) (place n x) = site n x := by
  have hn := place_pos hx
  have hs := pos_site (n := n) (i := x) (mem_box.mpr (by rw [mem_offsets] at hx; omega))
  unfold pos at hn hs
  exact Fin.ext (by omega)

theorem lifted_eq (hx : x.natAbs+1 < n) : lifted q n x = currentAt q x n := by
  rw [lifted,currentAt,place_site (x := x) (mem_offsets.mpr (by omega)),
    place_site (x := x+1) (mem_offsets.mpr (by omega))]

theorem lifted_mem (hx : x ∈ offsets n) (hg : r+N+1 ≤ x.natAbs) :
    lifted q n x ∈ supp n {i : ℤ | r+N ≤ i.natAbs} := by
  let T := {i : ℤ | r+N ≤ i.natAbs}
  have hi : pos (addSite (2*n) (place n x)) ∈ T := by
    rw [place_pos hx]
    change r+N ≤ x.natAbs
    omega
  have hj : pos (addSite (2*n) (place n (x+1))) ∈ T := by
    rw [mem_offsets] at hx
    by_cases h : x+1 = (n:ℤ)
    · rw [h,place_pos_end]
      change r+N ≤ (-(n:ℤ)).natAbs
      omega
    · rw [place_pos (mem_offsets.mpr (by omega))]
      change r+N ≤ (x+1).natAbs
      omega
  have hi' (s : Spin) := CARTrace.gen_mem (c := annihilator)
    (i := addSite (2*n) (place n x)) (S := {i | pos i ∈ T}) hi s
  have hj' (s : Spin) := CARTrace.gen_mem (c := annihilator)
    (i := addSite (2*n) (place n (x+1))) (S := {i | pos i ∈ T}) hj s
  have h (s : Spin) := (supp n T).smul_mem (sub_mem
    (mul_mem (star_mem (hi' s)) (hj' s)) (mul_mem (star_mem (hj' s)) (hi' s))) (-Complex.I/2)
  cases q
  · exact sub_mem (h .up) (h .down)
  · exact add_mem (h .up) (h .down)

end Hubbard.Line.RingWindow

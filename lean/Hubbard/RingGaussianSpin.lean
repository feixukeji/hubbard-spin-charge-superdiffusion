module

public import Hubbard.RingCumulantPhysical
public import Hubbard.YangianEdgeSpin
public import Hubbard.LineSusceptibility

/-!
# Longitudinal spin and centring on the periodic Hubbard chain

Spin reversal preserves the full periodic Hamiltonian at zero magnetic
field, even in the presence of a chemical potential.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.Gaussian
open Fock CARTrace Yangian RingWindow

variable (p : Model) {L n : ℕ}

def totalSpin (L : ℕ) : Chain.Space L := ∑ i, spinZ annihilator i

theorem same_ring (d : Fin L → Spin → Chain.Space L) :
    Yangian.Same d (ringH p L) (hamiltonian d Finset.univ (Chain.ringBonds L) p.U p.μ p.h) := by
  rw [ringH,hamiltonian,hamiltonian]
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum ?_) _)
  · rintro ⟨a,b⟩ _
    exact ((Yangian.same_hop d a b .up).add (Yangian.same_hop d a b .down)).add
      ((Yangian.same_hop d b a .up).add (Yangian.same_hop d b a .down))
  · intro a _
    have h (s : Spin) := (Yangian.same_hop d a a s).sub (Matches.one.smul (1/2))
    exact (h .up).mul (h .down)
  · intro a _
    exact (((Yangian.same_hop d a a .up).add (Yangian.same_hop d a a .down)).sub Matches.one).smul _
  · exact fun i _ => same_spin d i

theorem same_flip (hh : p.h = 0) (L : ℕ) : Yangian.Same flipCAR (ringH p L) (ringH p L) := by
  have he : hamiltonian flipCAR Finset.univ (Chain.ringBonds L) p.U p.μ p.h =
      ringH p L := by
    simp only [ringH,hamiltonian,flipCAR_bond,flipCAR_interaction,flipCAR_charge,
      hh,Complex.ofReal_zero,mul_zero,zero_smul]
  have h := same_ring p (L := L) flipCAR
  rw [he] at h
  exact h

theorem spin_zero (hh : p.h = 0) (i : Fin L) :
    ringExpect p (spinZ annihilator i) = 0 := by
  have h := (same_flip p hh L).gibbs_eq (same_spin flipCAR i)
    (car_chain L) (flipCAR_car L) p.β
  rw [flipCAR_spin] at h
  simp only [Thermal.gibbs,mul_neg,Matrix.trace_neg,neg_div] at h
  exact neg_eq_self.mp h.symm

theorem total_odd (hh : p.h = 0) (L k : ℕ) :
    ringExpect p ((totalSpin L)^(2*k+1)) = 0 := by
  have hs : Yangian.Same flipCAR (totalSpin L) (-totalSpin L) := by
    have h := Matches.sum (I := (Finset.univ : Finset (Fin L)))
      (fun i _ => same_spin flipCAR i)
    simpa only [totalSpin,flipCAR_spin,Finset.sum_neg_distrib] using h
  have he (j : ℕ) : Yangian.Same flipCAR ((totalSpin L)^j) ((-totalSpin L)^j) := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; exact Matches.one
    | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul hs
  have h := (same_flip p hh L).gibbs_eq (he (2*k+1)) (car_chain L) (flipCAR_car _) p.β
  rw [show (-totalSpin L)^(2*k+1) = -((totalSpin L)^(2*k+1)) by
    rw [pow_succ,pow_succ (totalSpin L),pow_mul,pow_mul,neg_sq,mul_neg]] at h
  simp only [Thermal.gibbs,mul_neg,Matrix.trace_neg,neg_div] at h
  exact neg_eq_self.mp h.symm

variable [NeZero n] {x : ℤ}

def spinAt (n : ℕ) [NeZero n] (x : ℤ) : Chain.Space (2*n) := spinZ annihilator (place n x)

theorem spinAt_norm (n : ℕ) [NeZero n] (x : ℤ) : ‖spinAt n x‖ ≤ 2 :=
  norm_density .spin _

theorem spinAt_mem {T : Set ℤ} (hx : x ∈ offsets n) (ht : x ∈ T) :
    spinAt n x ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ T} := by
  refine density_even (i := place n x) ?_ .spin
  change pos (addSite (2*n) (place n x)) ∈ T
  rwa [place_pos hx]

theorem spinAt_zero_mem (n : ℕ) [NeZero n] :
    spinAt n 0 ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box 0} :=
  spinAt_mem (T := (box 0 : Set ℤ)) (mem_offsets.mpr (by have := NeZero.pos n; omega))
    (zero_mem_box _)

theorem spinAt_translate (n : ℕ) [NeZero n] (x : ℤ) :
    spinAt n x = ringShift (x : Fin (2*n)) (spinAt n 0) := by
  have he := ringShift_density (x : Fin (2*n)) .spin (place n 0)
  rw [← place_add,zero_add] at he
  exact he.symm

theorem spin_sum (n : ℕ) [NeZero n] :
    ∑ x ∈ offsets n, spinAt n x = totalSpin (2*n) :=
  sum_place (fun i => spinZ annihilator i)

theorem spin_family (hh : p.h = 0) (n : ℕ) [NeZero n] :
    RingFamily p 0 2 (spinAt n 0) (spinAt n) := by
  have h := family p (spinAt_zero_mem n) (spinAt_norm n 0) (spin_zero p hh _)
  have he : spinAt n = fun x : ℤ => ringShift (x : Fin (2*n)) (spinAt n 0) :=
    funext (spinAt_translate n)
  rw [← he] at h
  exact h

theorem spinAt_match (hx : x ∈ offsets n) :
    EvenMatches (spinAt n x) (dens n .spin x) := by
  let i := place n x
  have h := ((evenMatch_hop i i .up).sub (evenMatch_hop i i .down)).smul (1/2)
  have he : spinZ (evenGen n) i = dens n .spin x := by
    change spinZ annihilator (addSite (2*n) (place n x)) = spinZ annihilator (site n x)
    rw [place_site hx]
  rw [← he]
  exact h

end Hubbard.Line.Gaussian

module

public import Hubbard.AuxPhysical
public import Hubbard.LineRingWindowSum

/-!
# Reflection with a total spin current on the physical ring

Reflection in a site reverses every oriented edge. The hopping energy is
even and the current is odd. Comparing the two CAR representations in the
Gibbs trace preserves the order of all insertions, even at coincident sites.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingReflection
open Fock CARTrace AuxPhysical
open RingWindow (total sum_ringBonds)

variable {L : ℕ} [NeZero L] (i : Fin L)

/-- Reflection fixing `i` in the cyclic group of sites. -/
def reflect : Equiv.Perm (Fin L) := Equiv.subLeft (i+i)

@[simp] theorem reflect_center : reflect i i = i := add_sub_cancel_right i i

theorem reflect_add (r : Fin L) : reflect i (i+r) = i-r := by
  change i+i-(i+r) = i-r
  abel

theorem reflect_edge (j : Fin L) : reflect i (j+1) + 1 = reflect i j := by
  change i+i-(j+1)+1 = i+i-j
  abel

abbrev Match (X Y : Chain.Space L) :=
  Matches annihilator (fun j => annihilator (reflect i j)) Set.univ X Y

theorem match_E (x y : Fin L) (s t : Spin) :
    Match i (Yangian.E annihilator x s y t)
      (Yangian.E annihilator (reflect i x) s (reflect i y) t) :=
  (Matches.gen (Set.mem_univ x) s).star.mul (Matches.gen (Set.mem_univ y) t)

theorem match_S (j : Fin L) (a : Fin 3) :
    Match i (S annihilator j a) (S annihilator (reflect i j) a) := by
  have h := match_E i j j
  fin_cases a
  · exact ((h .up .down).add (h .down .up)).smul (1/2)
  · exact ((h .up .down).sub (h .down .up)).smul (-Complex.I/2)
  · exact ((h .up .up).sub (h .down .down)).smul (1/2)

private theorem match_sites (f : Fin L → Chain.Space L)
    (h : ∀ j, Match i (f j) (f (reflect i j))) : Match i (∑ j, f j) (∑ j, f j) := by
  have hs : Match i (∑ j, f j) (∑ j, f (reflect i j)) := Matches.sum fun j _ => h j
  rwa [Equiv.sum_comp (reflect i) f] at hs

-- The reflected edge starts at the image of its old endpoint, including at the seam.
private theorem match_edges (F G : Fin L → Fin L → Chain.Space L)
    (h : ∀ j k, Match i (F j k) (G (reflect i k) (reflect i j))) :
    Match i (∑ e ∈ Chain.ringBonds L, F e.1 e.2) (∑ e ∈ Chain.ringBonds L, G e.1 e.2) := by
  have he : (∑ j, G (reflect i (j+1)) (reflect i j)) = ∑ k, G k (k+1) := by
    refine Eq.trans ?_ (((Equiv.addRight (1 : Fin L)).trans (reflect i)).sum_comp
      (fun k => G k (k+1)))
    refine Finset.sum_congr rfl fun j _ => ?_
    change G (reflect i (j+1)) (reflect i j) = G (reflect i (j+1)) (reflect i (j+1)+1)
    rw [reflect_edge]
  rw [sum_ringBonds (fun e => F e.1 e.2), sum_ringBonds (fun e => G e.1 e.2), ← he]
  exact Matches.sum fun j _ => h j (j+1)

variable (p : Model)

theorem match_H : Match i (ringH p L) (ringH p L) := by
  have hb := match_edges i (bond annihilator) (bond annihilator) (by
    intro j k
    rw [bond, bond, add_comm (hop annihilator (reflect i k) (reflect i j) .up + _)]
    have u (s : Spin) := match_E i j k s s
    have v (s : Spin) := match_E i k j s s
    exact ((u .up).add (u .down)).add ((v .up).add (v .down)))
  unfold ringH hamiltonian
  refine Matches.sub (Matches.sub (Matches.add hb.neg
    ((match_sites i (interaction annihilator) ?_).smul _))
    ((match_sites i (charge annihilator) ?_).smul _))
    ((match_sites i (spinZ annihilator) ?_).smul _)
  · intro j
    have u (s : Spin) := (match_E i j j s s).sub (Matches.one.smul (1/2))
    exact (u .up).mul (u .down)
  · intro j
    exact (((match_E i j j .up .up).add (match_E i j j .down .down)).sub Matches.one).smul _
  · exact fun j => match_S i j 2

theorem expect_eq {X Y : Chain.Space L} (h : Match i X Y) :
    ringExpect p X = ringExpect p Y :=
  (match_H i p).gibbs_eq h (car_chain L) ((car_chain L).reindex (reflect i).toEmbedding) p.β

omit [NeZero L] in
private theorem current_rev (x y : Fin L) :
    -current annihilator .spin y x = current annihilator .spin x y := by
  have h (s : Spin) : flux annihilator y x s = -flux annihilator x y s := by
    rw [flux, flux, ← smul_neg, neg_sub]
  rw [current, spinCurrent, spinCurrent, h, h, neg_sub_neg, neg_sub]

omit [NeZero L] in
private theorem expect_neg (X : Chain.Space L) : ringExpect p (-X) = -ringExpect p X := by
  rw [ringExpect, ringExpect, Thermal.gibbs, Thermal.gibbs, mul_neg, Matrix.trace_neg, neg_div]

variable {n : ℕ}

theorem match_total [NeZero n] (i : Fin (2*n)) : Match i (total .spin n) (-total .spin n) := by
  rw [total, ← Finset.sum_neg_distrib]
  refine match_edges i (current annihilator .spin) (fun j k => -current annihilator .spin j k) ?_
  intro j k
  rw [current_rev]
  have h (s : Spin) := ((match_E i j k s s).sub (match_E i k j s s)).smul (-Complex.I/2)
  exact (h .up).sub (h .down)

theorem total_expect_zero (hn : 0 < n) : ringExpect p (total .spin n) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := expect_eq 0 p (match_total (n := n) 0)
  rw [expect_neg] at h
  exact neg_eq_self.mp h.symm

theorem total_spin_zero (hn : 0 < n) (i : Fin (2*n)) (a : Fin 3) :
    ringExpect p (total .spin n * S annihilator i a) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := expect_eq i p ((match_total i).mul (match_S i i a))
  rw [reflect_center, neg_mul, expect_neg] at h
  exact neg_eq_self.mp h.symm

theorem total_spin_pair [NeZero n] (i j : Fin (2*n)) (a b : Fin 3) :
    ringExpect p (total .spin n * S annihilator i a * S annihilator j b) =
      -ringExpect p (total .spin n * S annihilator i a * S annihilator (reflect i j) b) := by
  have h := expect_eq i p (((match_total i).mul (match_S i i a)).mul (match_S i j b))
  rwa [reflect_center, neg_mul, neg_mul, expect_neg] at h

/-- Opposite displacements cancel without interchanging the spin factors. -/
theorem total_spin_pair_reflect (hn : 0 < n) (i r : Fin (2*n)) (a b : Fin 3) :
    ringExpect p (total .spin n * S annihilator i a * S annihilator (i+r) b) =
      -ringExpect p (total .spin n * S annihilator i a * S annihilator (i-r) b) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := total_spin_pair p i (i+r) a b
  rwa [reflect_add] at h

theorem total_spin_pair_sum_zero (hn : 0 < n) (i : Fin (2*n)) (a b : Fin 3) :
    ∑ r : Fin (2*n), ringExpect p (total .spin n * S annihilator i a * S annihilator r b) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let f := fun r => ringExpect p (total .spin n * S annihilator i a * S annihilator r b)
  have h : ∑ r, f r = ∑ r, -f (reflect i r) :=
    Finset.sum_congr rfl fun r _ => total_spin_pair p i r a b
  rw [Finset.sum_neg_distrib, Equiv.sum_comp (reflect i) f] at h
  exact neg_eq_self.mp h.symm

end Hubbard.Line.RingReflection

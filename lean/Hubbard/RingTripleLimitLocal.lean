module

public import Hubbard.RingTileNorm
public import Hubbard.LineTriple
public import Hubbard.RingCumulantDecay
public import Hubbard.LineRingWindowShift
public import Hubbard.LineRingWindowSpatial

/-!
# Ordered current-spin-spin correlations on a ring and on the line

Translate the first spin to the central coordinate and sum the current
over all centred offsets. For small offsets all three factors admit the
same local representative in the odd box used to compare the two states.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingTripleLimit
open Fock CARTrace RingWindow Spin Finset

def index : Axis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

def S {L : ℕ} (a : Axis) (i : Fin L) := AuxPhysical.S annihilator i (index a)

variable (p : Model) (a b : Axis) {n m d : ℕ} {x : ℤ}

def lineTerm (d : ℕ) (x : ℤ) :=
  state p (currentOp .spin x * (spinAxis a 0 * spinAxis b (d : ℤ)))

theorem S_norm {L : ℕ} (i : Fin L) : ‖S a i‖ ≤ 1 :=
  RingTileNorm.spin_bound i (index a)

theorem S_zero (hh : p.h = 0) {L : ℕ} (i : Fin L) : ringExpect p (S a i) = 0 :=
  RingTileNorm.spin_zero p hh i (index a)

theorem S_even {L : ℕ} {T : Set (Fin L)} {i : Fin L} (hi : i ∈ T) :
    S a i ∈ evenAlg annihilator T := by
  have h (s t : Spin) : Yangian.E annihilator i s i t ∈ evenAlg annihilator T :=
    StarAlgebra.subset_adjoin ℂ _
      ⟨_, ⟨i, hi, s, Or.inr rfl⟩, _, ⟨i, hi, t, Or.inl rfl⟩, rfl⟩
  cases a
  · exact (evenAlg annihilator T).smul_mem (add_mem (h up down) (h down up)) (1/2 : ℂ)
  · exact (evenAlg annihilator T).smul_mem (sub_mem (h up down) (h down up)) (-Complex.I/2)
  · exact (evenAlg annihilator T).smul_mem (sub_mem (h up up) (h down down)) (1/2 : ℂ)

theorem S_shift {L : ℕ} [NeZero L] (u i : Fin L) :
    ringShift u (S a i) = S a (i+u) := by
  cases a <;> simp [S, index, AuxPhysical.S, AuxPhysical.bilinear, Yangian.E, map_star]

private theorem S_site (m : ℕ) (x : ℤ) : S a (site m x) = spinAxisAt a x m := by
  cases a <;> rfl

private theorem S_local (hx : x.natAbs ≤ m) : LocalAt m (spinAxisAt a x) := by
  have h (s : Spin) : LocalAt m (SAt x s) :=
    (localAt_destroy (box_mono hx (mem_box_natAbs x)) s).adjoint.mul
      (localAt_destroy (box_mono hx (mem_box_natAbs x)) (Yangian.opp s))
  cases a
  · exact ((h up).add (h down)).smul _
  · exact ((h up).sub (h down)).smul _
  · exact densityAt_localAt .spin x hx

variable [NeZero n]

def ringTerm (n : ℕ) [NeZero n] (d : ℕ) (x : ℤ) :=
  ringExpect p (RingWindow.bond .spin n x * (S a (place n 0) * S b (place n d)))

theorem row_eq (n : ℕ) [NeZero n] (d : ℕ) :
    ringExpect p (total .spin n * (S a 0 * S b (d : Fin (2*n)))) =
      ∑ x ∈ offsets n, ringTerm p a b n d x := by
  have hd : (d : Fin (2*n)) + place n 0 = place n d := by
    rw [add_comm, ← Int.cast_natCast, ← place_add, zero_add]
  rw [← ringShift_expect p (place n 0), map_mul, shift_total, map_mul,
    S_shift, S_shift, zero_add, hd, total_eq, sum_mul, ringExpect_finsetSum]
  rfl

private theorem S_match (hx : x ∈ offsets n) :
    EvenMatches (S a (place n x)) (spinAxisAt a x n) := by
  rw [← S_site, ← place_site hx]
  let i := place n x
  have h (s t : Spin) : EvenMatches (Yangian.E annihilator i s i t)
      (Yangian.E annihilator (addSite (2*n) i) s (addSite (2*n) i) t) :=
    (evenMatch_gen i s).star.mul (evenMatch_gen i t)
  cases a
  · exact ((h up down).add (h down up)).smul (1/2)
  · exact ((h up down).sub (h down up)).smul (-Complex.I/2)
  · exact ((h up up).sub (h down down)).smul (1/2)

theorem near (hn : m+1+m+1 ≤ n) (hd : d ≤ m) (hx : x.natAbs ≤ m) :
    ‖ringTerm p a b n d x - lineTerm p a b d x‖ ≤
      4 * seamRate p ^ m + 16 * rate p ^ m := by
  let X := currentAt .spin x * (spinAxisAt a 0 * spinAxisAt b d)
  have hl : LocalAt (m+1) X :=
    (currentAt_localAt .spin x (by rw [mem_box]; omega) (by rw [mem_box]; omega)).mul
      ((S_local a (by simp)).mul (S_local b (by omega)))
  have ht := hl.ring_error_even p (n := n) (N := m) hn
  have hc := bond_match (n := n) .spin x
  rw [lifted_eq .spin (by omega)] at hc
  have he : evenRead (X n) =
      RingWindow.bond .spin n x * (S a (place n 0) * S b (place n d)) :=
    evenRead_eq (hc.mul ((S_match a (mem_offsets.mpr (by omega))).mul
      (S_match b (mem_offsets.mpr (by omega)))))
  have hw : omega p X = lineTerm p a b d x := by
    rw [lineTerm, currentOp, ← spinAxisAt_eq, ← spinAxisAt_eq,
      ← ofQuasi_mul, ← ofQuasi_mul, state_ofQuasi]
  have hb : ‖X (m+1)‖ ≤ 2 := by
    simp only [X, Pi.mul_apply, ← S_site]
    exact (norm_mul_le_of_le (norm_currentAt .spin x _) (norm_mul_le_of_le
      (S_norm a _) (S_norm b _))).trans (by norm_num)
  rw [he, hw] at ht
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (seamRate_pos p).le _)) (mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (rate_pos p).le _)))

end Hubbard.Line.RingTripleLimit

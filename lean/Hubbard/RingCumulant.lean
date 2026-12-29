module

public import Hubbard.LineRingWindowBonds
public import Hubbard.CumulantExponent
public import Hubbard.EvenCAR

/-!
# Ordered cumulants on a periodic Hubbard ring

Fix the distinguished factor at the origin of the folded interval.
A cut in the radial coordinates separates the two groups without
placing any condition on the position of the periodic seam.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset RingWindow

def ringShell (n : ℕ) (x : ℤ) (R : ℕ) : Set (Fin (2*n)) :=
  {i | x.natAbs ≤ (pos (addSite (2*n) i)).natAbs + R ∧
    (pos (addSite (2*n) i)).natAbs ≤ x.natAbs + R}

structure RingFamily (p : Model) {n : ℕ} (R : ℕ) (B : ℝ) (A : Chain.Space (2*n))
    (X : ℤ → Chain.Space (2*n)) : Prop where
  anchor : A ∈ evenSupp n (box R : Set ℤ)
  support : ∀ x ∈ offsets n, X x ∈ evenAlg annihilator (ringShell n x R)
  anchor_bound : ‖A‖ ≤ B
  bound : ∀ x ∈ offsets n, ‖X x‖ ≤ B
  centered : ringExpect p A = 0
  translate : ∀ k : ℕ, ringExpect p ((∑ x ∈ offsets n, X x)^(k+1)) =
    ((2*n:ℕ):ℂ) * ringExpect p (A * (∑ x ∈ offsets n, X x)^k)

variable (p : Model) {ι : Type*} [LinearOrder ι] {L n R N k : ℕ}
  {A : Chain.Space (2*n)} {X : ι → Chain.Space (2*n)} {S P : Finset ι} {x : ι → ℤ}

theorem ringExpect_unit (L : ℕ) : ringExpect p (1 : Chain.Space L) = 1 := by
  rw [ringExpect,Thermal.gibbs,mul_one]
  exact div_self (Thermal.partition_ne_zero (ring_self p L) _)

theorem ringExpect_contract (Y : Chain.Space L) : ‖ringExpect p Y‖ ≤ ‖Y‖ :=
  norm_trace_div_le (Thermal.boltzmann_posDef (ring_self p L) _) _

theorem ring_ordered_gap (hn : 0 < n) (hN : 0 < N)
    (ha : A ∈ evenSupp n (box R : Set ℤ))
    (hx : ∀ i ∈ S, X i ∈ evenAlg annihilator (ringShell n (x i) R))
    (hP : ¬ S ⊆ P)
    (hl : ∀ i ∈ S ∩ P, (x i).natAbs ≤ k)
    (hr : ∀ j ∈ S \ P, k+2*R+N ≤ (x j).natAbs) :
    ‖ordered (ringExpect p) A X S‖ ≤
      cost S.card * ((2 * seamRate p ^ N) * (‖A‖ * ∏ i ∈ S, ‖X i‖)) := by
  have hp := seamRate_pos p
  have hu : A ∈ evenSupp n (box (k+R) : Set ℤ) := by
    refine alg_mono (fun i hi => ?_) ha
    have := mem_box.mp hi
    exact mem_box.mpr (by omega)
  have h₁ (i) (hi : i ∈ S ∩ P) : X i ∈ evenSupp n (box (k+R) : Set ℤ) := by
    refine alg_mono (fun j hj => ?_) (evenAlg_le (hx i (mem_inter.mp hi).1))
    have := hj.2.trans (Nat.add_le_add_right (hl i hi) R)
    exact mem_box.mpr (by omega)
  have h₂ (j) (hj : j ∈ S \ P) :
      X j ∈ evenSupp n {y : ℤ | k+R+N ≤ y.natAbs} := by
    refine alg_mono (fun i hi => ?_) (evenAlg_le (hx j (mem_sdiff.mp hj).1))
    change k+R+N ≤ (pos (addSite (2*n) i)).natAbs
    have := hi.1
    have := hr j hj
    omega
  refine ordered_split (ringExpect_unit p _) (ringExpect_contract p) (by positivity)
    ?_ hu hP h₁ h₂ ?_
  · intro Y hY Z hZ
    exact (ring_cluster_even p hn hY hZ).trans_eq (by ring)
  · intro i hi j hj
    refine even_comm (car_chain _) ?_ (hx i (mem_inter.mp hi).1)
      (evenAlg_le (hx j (mem_sdiff.mp hj).1))
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have := hz.2
    have := hz'.1
    have := hl i hi
    have := hr j hj
    omega

theorem ring_ordered_radius (hn : 0 < n) (ha : A ∈ evenSupp n (box R : Set ℤ))
    (hx : ∀ i ∈ S, X i ∈ evenAlg annihilator (ringShell n (x i) R))
    {D : ℕ} (hd : D ∈ insert 0 (S.image fun i => (x i).natAbs)) :
    ‖ordered (ringExpect p) A X S‖ ≤
      cost S.card * ((2 * seamRate p ^ (D / (S.card+1) - 2*R)) *
        (‖A‖ * ∏ i ∈ S, ‖X i‖)) := by
  let d := D / (S.card+1) - 2*R
  by_cases h : d = 0
  · rw [show D / (S.card+1) - 2*R = 0 from h,pow_zero,mul_one]
    refine (norm_ordered (ringExpect_contract p) A X S).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num))
      (cost_nonneg _)
  have hg : 0 < D / (S.card+1) := by unfold d at h; omega
  obtain ⟨j,h₁,h₂,hj⟩ := exists_gap (S.image fun i => ((x i).natAbs:ℤ))
    (u := 0) (v := D) (l := S.card+1) (by omega) hg
    (card_image_le.trans (Nat.le_succ _)) (by simpa using Nat.mul_div_le D (S.card+1))
  let P := S.filter fun i => (x i).natAbs ≤ j.toNat
  have hp : ¬ S ⊆ P := by
    intro hs
    rcases mem_insert.mp hd with rfl | hd
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have := (mem_filter.mp (hs hi)).2
    omega
  refine ring_ordered_gap p (k := j.toNat) hn (show 0 < d by omega) ha hx hp
    (fun i hi => (mem_filter.mp (mem_inter.mp hi).2).2) ?_
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  have hn' : ¬ (x i).natAbs ≤ j.toNat := fun hh => hi' (mem_filter.mpr ⟨hi,hh⟩)
  have he := hj _ (mem_image_of_mem _ hi)
  unfold d at *
  omega

end Hubbard.Line

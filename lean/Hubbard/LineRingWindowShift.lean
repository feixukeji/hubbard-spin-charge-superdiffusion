module

public import Hubbard.SectorJensenInvariance
public import Hubbard.LineRingWindowTruncate

/-!
# Translation of the distinguished factor

For a translation-invariant matrix on the right, the expectation against
a spatial sum equals the ring length times the expectation against the
central term. This gives both the power identity for moments and the
exact displacement expansion of the physical current correlation.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) (q : Channel) {n : ℕ} [NeZero n]
  {A : Chain.Space (2*n)} {X : ℤ → Chain.Space (2*n)}

theorem translates_sum (h : ∀ x ∈ offsets n, X x = ringShift (x : Fin (2*n)) A) :
    ∑ x ∈ offsets n, X x = ∑ i, ringShift i A := by
  rw [← sum_cast (n := n) (fun i => ringShift i A)]
  exact Finset.sum_congr rfl h

theorem shift_sum (h : ∀ x ∈ offsets n, X x = ringShift (x : Fin (2*n)) A)
    (i : Fin (2*n)) :
    ringShift i (∑ x ∈ offsets n, X x) = ∑ x ∈ offsets n, X x := by
  rw [translates_sum h,map_sum]
  simp only [← ringShift_add]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun y => ringShift y A)

theorem expect_left (h : ∀ x ∈ offsets n, X x = ringShift (x : Fin (2*n)) A)
    {B : Chain.Space (2*n)} (hb : ∀ i, ringShift i B = B) :
    ringExpect p ((∑ x ∈ offsets n, X x) * B) = ((2*n:ℕ):ℂ) * ringExpect p (A * B) := by
  rw [translates_sum h,Finset.sum_mul]
  have hs : ringExpect p (∑ i : Fin (2*n), ringShift i A * B) =
      ∑ i : Fin (2*n), ringExpect p (ringShift i A * B) := by
    simp only [ringExpect,gibbs,Finset.mul_sum,Matrix.trace_sum,Finset.sum_div]
  rw [hs]
  have hc (i : Fin (2*n)) : ringExpect p (ringShift i A * B) = ringExpect p (A * B) := by
    rw [← ringShift_expect p i (A*B),map_mul,hb]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem expect_pow_succ (h : ∀ x ∈ offsets n, X x = ringShift (x : Fin (2*n)) A) (k : ℕ) :
    ringExpect p ((∑ x ∈ offsets n, X x)^(k+1)) =
      ((2*n:ℕ):ℂ) * ringExpect p (A * (∑ x ∈ offsets n, X x)^k) := by
  rw [pow_succ']
  exact expect_left p h (fun i => by rw [map_pow,shift_sum h])

theorem bond_translate (x : ℤ) : bond q n x = ringShift (x : Fin (2*n)) (bond q n 0) := by
  have h (y : ℤ) := place_add (n := n) y x
  cases q <;> simp only [bond,current,spinCurrent,chargeCurrent,flux,hop,
    map_sub,map_add,map_smul,map_mul,map_star,ringShift_annihilator,← h,zero_add,add_comm 1 x]

theorem shift_total (i : Fin (2*n)) : ringShift i (total q n) = total q n := by
  rw [total_eq]
  exact shift_sum (fun x _ => bond_translate q x) i

theorem total_corr (t : ℝ) :
    corr p.β t (ringH p (2*n)) (total q n) (total q n) =
      ((2*n:ℕ):ℂ) * ∑ x ∈ offsets n, displacement p q n x t := by
  have hs := expect_left p (n := n) (X := bond q n)
    (fun x _ => bond_translate q x) (B := evolve t (ringH p (2*n)) (total q n))
    (fun i => by rw [ringShift_evolve,shift_total])
  rw [← total_eq] at hs
  refine hs.trans (congrArg (((2*n:ℕ):ℂ) * ·) ?_)
  rw [total_eq]
  simp only [ringExpect,gibbs,evolve,Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum,
    Finset.sum_div,displacement,corr]

end Hubbard.Line.RingWindow

module

public import Hubbard.RingTileNormBoundary

/-!
# A common dimension-independent bound for the tile and the residual

Use the physical insertion with at most two tiles. The corrected insertion
also has two products with endpoint coefficients. All coefficient sums
then have at most seven summands, and the length restricts the number of
cuts independently of the size of the ring.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingTileNorm
open Fock AuxSplit AuxTile AuxRebuild AuxEndpoint AuxEnds AuxConvolution Finset

variable {L l r k : ℕ}

private theorem product_bound {X Y : Series (Mat (Chain.Space L))} {C D : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hx : ∀ a b i, b-a ≤ 6 → Entries (X a b i) C)
    (hy : ∀ a b i, b-a ≤ 6 → Entries (Y a b i) D)
    (h : r-l ≤ 6) (hk : k ≤ 6) :
    Entries ((X ⋆ᵢ Y) l r k) ((7 : ℕ) * (7 * (2 * (C*D)))) := by
  have hs : (Icc l r).card ≤ 7 := by rw [Nat.card_Icc]; omega
  refine Entries.sum hs (by positivity) fun m hm => ?_
  have := mem_Icc.mp hm
  exact Entries.convolution hk (fun i _ => hx l m i (by omega)) (fun i _ => hy m r i (by omega))

private theorem pair_bound (U : ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hx : ∀ a b i, b-a ≤ 6 → Entries (W' (L := L) annihilator U (range L) a b i) C)
    (h : r-l ≤ 6) (hk : k ≤ 6) :
    Entries (AuxInsertion.pair (L := L) annihilator U l r k)
      ((6 : ℕ) * (4 * (7 * (2*(C*C))) + (7 * (2*(C*C))) * 4)) := by
  rw [AuxInsertion.pair_eq]
  have hs : (Ioo l r).card ≤ 6 := by rw [Nat.card_Ioo]; omega
  refine Entries.sum hs (by positivity) fun m hm => ?_
  have := mem_Ioo.mp hm
  exact (Entries.convolution hk (fun i _ => hx l m i (by omega))
    (fun i _ => hx m r i (by omega))).derivative (join_bound L m)

/-- One constant works for both families and every physical matrix size,
including a zero-length interval. The coupling need not be nonzero. -/
theorem uniform (U μ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (L l r : ℕ), l ≤ r → r ≤ L → r-l ≤ 6 →
      ∀ (k : ℕ) (i j : Fin 2),
        ‖W' (L := L) annihilator U (range L) l r k i j‖ ≤ B ∧
        ‖AuxConvolution.residual (L := L) annihilator U μ l r k i j‖ ≤ B := by
  obtain ⟨C, hC, hx⟩ := tile_bound U
  obtain ⟨E, hE, he⟩ := endpoint_bound U
  let D := hamCost U μ * C + C * hamCost U μ
  let J := 7 * (2 * (C*C))
  let R := D + (6 : ℕ) * (4 * J + J * 4) + E + E +
    (7 : ℕ) * (7 * (2 * (C*E))) + (7 : ℕ) * (7 * (2 * (E*C)))
  refine ⟨max C R, hC.trans (le_max_left ..), fun L l r hl hr h k i j => ?_⟩
  refine ⟨(hx L l r k h i j).trans (le_max_left ..), ?_⟩
  by_cases hk : k ≤ 6
  · have hd := (hx L l r k h).derivative (ham_bound U μ L h)
    have hp := pair_bound U hC (hx L) h hk
    rw [AuxInsertion.pair_eq] at hp
    have ha := product_bound (Y := left (L := L) annihilator U) hC hE (hx L)
      (fun a b t _ => (he L a b t).1) h hk
    have hb := product_bound (X := right (L := L) annihilator U) hE hC
      (fun a b t _ => (he L a b t).2) (hx L) h hk
    have hw := (((((hd.add hp).sub (he L l r k).1).sub (he L l r k).2).add ha).add hb)
    rw [AuxConvolution.residual, corrected]
    simp only [Pi.add_apply, Pi.sub_apply, AuxInsertion.insertion U μ (car_chain L) hl hr]
    exact (hw i j).trans (le_max_right C R)
  · rw [AuxInsertion.residual_support U μ (car_chain L) hl hr (Or.inr (by omega)),
      Matrix.zero_apply, norm_zero]
    exact zero_le_one.trans (hC.trans (le_max_left ..))

end Hubbard.RingTileNorm

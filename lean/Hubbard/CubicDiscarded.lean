module

public import Hubbard.CubicTermBounds
public import Hubbard.CubicRelativeNear
public import Hubbard.CubicLayerCount

/-!
# Near-collision loss of the three cubic residuals

A difference may extend the support by one lattice step. We count
directly in the common window, so this extension and the shifted bond
endpoints are included. The nonzero old coordinates obey the same
spacing bounds as in the full residuals.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {m g : ℕ} {R D ℓ d u M : ℝ} {G : OldSites m → Kernel}
  {f : Profile m} {L : Fin m → ℝ}

theorem card_discarded (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u)
    (T : Finset (ℤ × ℤ)) (hT : T ⊆ window 1 ℓ ×ˢ window 1 ℓ)
    (hne : ∀ q ∈ T, ∃ t, (G - retain u G) t 0 q.1 q.2 ≠ 0) :
    (T.card:ℝ) ≤ 675*u*ℓ := by
  have hs : T ⊆ closeOffsets (5*ℓ) u (0-0) (0-0) := by
    rintro ⟨r,s⟩ h
    obtain ⟨t,ht⟩ := hne _ h
    have hg : minGap 0 r s < 2*u := by
      simpa using (discarded_support (zero_lt_one.trans_le hu) ht).2
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp (hT h)
    have hr' : |(r:ℝ)| ≤ 2*ℓ+3 := window_bound hr
    have hs' : |(s:ℝ)| ≤ 2*ℓ+3 := window_bound hs
    refine mem_closeOffsets (i := r) (j := s) ?_ ?_
    · simp only [diameter,add_zero,sub_zero,max_le_iff]
      exact ⟨⟨by linarith,by linarith⟩,(abs_sub ..).trans (by linarith)⟩
    · simp only [add_zero]
      linarith
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    ((card_closeOffsets (show 1 ≤ 5*ℓ by linarith) hu _ _).trans_eq ?_)
  ring

theorem discarded_triple (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hM : 0 ≤ M)
    (hrow : ∀ r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖G t 0 r s‖^2 ≤ M^2)
    (hnear : ∀ r s t, G t 0 r s ≠ 0 → Nearby g (d-2*ℓ-3) t ![0,r,s]) :
    TripleBound ℓ d g (G - retain u G) (675*u*ℓ) M := by
  refine ⟨hM,?_,card_discarded hℓ hu,fun r s t ht =>
    hnear r s t (discarded_support (zero_lt_one.trans_le hu) ht).1⟩
  intro r s B
  exact (Finset.sum_le_sum fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (discarded_le u G t 0 r s) 2).trans (hrow r s B)

theorem RelativeScale.discarded_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hd : Separated g d f) (hu : 1 ≤ u)
    (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i)
    (hG : ∀ r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖rawOff ℓ f t 0 r s‖^2 ≤ M^2)
    (hH : ∀ r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖rawLast ℓ f t 0 r s‖^2 ≤ M^2)
    (hI : ∀ i r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖rawOld ℓ f i t 0 r s‖^2 ≤ (L i)^2)
    (b : Axis) (a : Fin m → Axis) :
    ‖discardedTerms hh D ℓ u f b a‖ ≤
      tripleCost p * Real.sqrt (675*u*ℓ) * (M + ∑ i, L i) := by
  have hℓ := zero_lt_one.trans_le h.width
  exact h.tripleTerms_bound hh
    (discarded_triple h.width hu hM hG (hd.rawOff_near hℓ))
    (discarded_triple h.width hu hM hH (hd.rawLast_near hℓ))
    (fun i => discarded_triple h.width hu (hL i) (hI i) (hd.rawOld_near hℓ i))
    le_rfl b a

end Hubbard.Line.Cubic

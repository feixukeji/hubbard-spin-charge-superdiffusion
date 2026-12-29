module

public import Hubbard.LineConditional
public import Hubbard.CutInclusion

/-!
# Uniqueness of the positive-temperature Hubbard KMS state on the full CAR algebra

Use two separated blocks of possible cuts, each of size N. In the signed
sum over their union every term meeting both blocks has limiting discrepancy
zero by the local KMS calculation. Inclusion-exclusion therefore bounds
the uncut discrepancy by three exponentially small replica residuals.
Only then is N sent to infinity. No parity or spatial symmetry of the
candidate state is assumed.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Line

/-- Positivity, normalization and the full analytic strip condition. -/
structure IsKMSState (p : Model) (φ : ChainAlg →L[ℂ] ℂ) : Prop where
  positive : ∀ a, 0 ≤ a → 0 ≤ φ a
  one : φ 1 = 1
  kms : IsKMS p φ

theorem state_isKMSState (p : Model) (hβ : 0 < p.β) : IsKMSState p (state p) :=
  ⟨fun _ => state_nonneg p, state_one p, state_isKMS p hβ⟩

def weightCoeff (p : Model) : ℂ := -(Cut.delta (2 * cutBound p ^ 2) : ℂ)

variable {p : Model} {φ : ChainAlg →L[ℂ] ℂ} {X : Family}

namespace IsKMSState

theorem restrict_positive (hφ : IsKMSState p φ) (n : ℕ) (A : Mat n)
    (ha : A.PosSemidef) : 0 ≤ restrictBox φ n A := by
  rw [restrictBox_apply]
  apply hφ.positive
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [map_mul, map_star]
  exact star_mul_self_nonneg _

theorem discrepancy_bound (hφ : IsKMSState p φ)
    (X : Family) (L : Finset ℤ) (n : ℕ) :
    ‖cutSum (weightCoeff p) L (discrepancy p φ X n)‖ ≤
      rate p ^ L.card * (2 * ‖act p ((p.β:ℂ)/2) X n‖) := by
  obtain ⟨d, hd, he⟩ := exists_cutIndex L
  rw [cutSum_eq_image _ _ _ hd he, ← sandwich_full]
  exact replica_sum_le p n (restrictBox φ n) (hφ.restrict_positive n)
    (by rw [restrictBox_apply, map_one, hφ.one]) (X n) L.card
    (fun s => box n \ s.image d) (by simp) (weight_estimates_image p n (box n) hd L.card)

/-- The size of a cut block is independent of the fixed support radius. -/
theorem local_bound (hφ : IsKMSState p φ) (hβ : 0 < p.β) (hx : Local X) (N : ℕ) :
    ‖φ (ofQuasi hx.quasi) - state p (ofQuasi hx.quasi)‖ ≤
      3 * (rate p ^ N * (2 * ‖ofQuasi (hx.act_quasi p ((p.β:ℂ)/2))‖)) := by
  obtain ⟨b, hb⟩ := hx
  let L := Finset.Ico (-(b:ℤ) - N) (-(b:ℤ))
  let R := Finset.Ico (b:ℤ) ((b:ℤ) + N)
  have hL : L.card = N := by unfold L; rw [Int.card_Ico]; omega
  have hR : R.card = N := by unfold R; rw [Int.card_Ico]; omega
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    simp only [L, R, Finset.mem_Ico] at hi hi'
    omega
  have hLR : (L∪R).card = N + N := by rw [Finset.card_union_of_disjoint hdis, hL, hR]
  let F := discrepancy p φ X
  let c := weightCoeff p
  have hmix : Tendsto (fun n => cutSum c (L∪R) (F n) - cutSum c L (F n) -
      cutSum c R (F n) + F n ∅) atTop (𝓝 0) := by
    refine tendsto_cutSum_union c hdis F ?_
    intro D _ h₁ h₂
    obtain ⟨l, hl⟩ := h₁
    obtain ⟨r, hr⟩ := h₂
    obtain ⟨hlD, hlL⟩ := Finset.mem_inter.mp hl
    obtain ⟨hrD, hrR⟩ := Finset.mem_inter.mp hr
    exact hφ.kms.tendsto_discrepancy hβ hb (Finset.mem_Ico.mp hlL).2
      (Finset.mem_Ico.mp hrR).1 hlD hrD
  have hx' : Local X := ⟨b, hb⟩
  have ht := ((hφ.kms.tendsto_discrepancy_empty hβ hφ.one hx').sub hmix).norm
  rw [sub_zero] at ht
  have hu := (((hx'.act_quasi p ((p.β:ℂ)/2)).tendsto_norm_ofQuasi.const_mul 2).const_mul
    (rate p ^ N)).const_mul 3
  refine le_of_tendsto_of_tendsto ht hu (Eventually.of_forall fun n => ?_)
  change ‖F n ∅ - (cutSum c (L∪R) (F n) - cutSum c L (F n) -
    cutSum c R (F n) + F n ∅)‖ ≤ _
  rw [show F n ∅ - (cutSum c (L∪R) (F n) - cutSum c L (F n) -
       cutSum c R (F n) + F n ∅) =
    cutSum c L (F n) + cutSum c R (F n) - cutSum c (L∪R) (F n) by ring]
  have h₁ := hφ.discrepancy_bound X L n
  have h₂ := hφ.discrepancy_bound X R n
  have h₃ := hφ.discrepancy_bound X (L∪R) n
  rw [hL] at h₁
  rw [hR] at h₂
  rw [hLR] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (Nat.le_add_right N N))
    (by positivity))
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₄).trans (le_of_eq (by ring)))

theorem local_eq (hφ : IsKMSState p φ) (hβ : 0 < p.β) (hx : Local X) :
    φ (ofQuasi hx.quasi) = state p (ofQuasi hx.quasi) := by
  have ht := ((rate_tendsto p).mul_const
    (2 * ‖ofQuasi (hx.act_quasi p ((p.β:ℂ)/2))‖)).const_mul 3
  rw [zero_mul, mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall (hφ.local_bound hβ hx))))

/-- Equality on the separated completion follows by density and continuity. -/
theorem eq_state (hφ : IsKMSState p φ) (hβ : 0 < p.β) : φ = state p := by
  have hs : {a : ChainAlg | ∃ X : Family, ∃ hx : Local X, ofQuasi hx.quasi = a} ⊆
      {a | φ a = state p a} := by
    rintro _ ⟨X,hx,rfl⟩
    exact hφ.local_eq hβ hx
  apply ContinuousLinearMap.ext
  exact fun a => closure_minimal hs (isClosed_eq φ.continuous (state p).continuous)
    (dense_local a)

end IsKMSState

/-- Existence and uniqueness on all integer sites for every finite positive
inverse temperature and all real interaction strength, chemical potential
and magnetic field. -/
theorem exists_unique_kms (p : Model) (hβ : 0 < p.β) :
    ∃! φ : ChainAlg →L[ℂ] ℂ, IsKMSState p φ :=
  ⟨state p, state_isKMSState p hβ, fun _ hφ => hφ.eq_state hβ⟩

end Hubbard.Line

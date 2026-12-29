module

public import Hubbard.LineInterior
public import Hubbard.LineSandwich
public import Hubbard.LocalKMSUnique
public import Hubbard.KMSApprox
public import Hubbard.LineReplicaState

/-!
# Arbitrary KMS states after two separating cuts

Fix the set of cuts while taking the thermodynamic limit. The sandwich
functional need not be normalized, positive or convergent. Its twisted
commutator errors on the isolated finite algebra tend to zero. Algebraic
uniqueness forces the correct Gibbs ratios on that algebra. This also
handles odd observables and extra cuts between the two chosen ones.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Hubbard.Line

variable (p : Model) (φ : ChainAlg →L[ℂ] ℂ) (D : Finset ℤ)

/-- The restriction of a bounded functional to a finite matrix algebra. -/
def restrictBox (n : ℕ) : Mat n →ₗ[ℂ] ℂ :=
  φ.toLinearMap.comp (boxEmbed n).toAlgHom.toLinearMap

@[simp] theorem restrictBox_apply (n : ℕ) (A : Mat n) :
    restrictBox φ n A = φ (boxEmbed n A) := rfl

/-- Regard the cut functional on box n as a linear form on a fixed box k. -/
def cutForm (k n : ℕ) : Mat k →ₗ[ℂ] ℂ where
  toFun A := psi p φ D n (liftBox k A n)
  map_add' X Y := by
    by_cases hn : k ≤ n
    · simp only [psi, sandwich, liftBox_apply hn, map_add, mul_add, add_mul]
    · simp [psi, sandwich, liftBox, hn]
  map_smul' z X := by
    by_cases hn : k ≤ n
    · simp only [psi, sandwich, liftBox_apply hn, map_smul, mul_smul_comm,
        smul_mul_assoc, RingHom.id_apply]
    · simp [psi, sandwich, liftBox, hn]

theorem cutForm_apply {k n : ℕ} (hn : k ≤ n) (A : Mat k) :
    cutForm p φ D k n A = psi p φ D n (boxInclusion hn A) := by
  change psi _ _ _ _ (liftBox k A n) = _
  rw [liftBox_apply hn]

/-- The normalized two-copy difference tested on a finite set of cuts. -/
def discrepancy (X : Family) (n : ℕ) (D : Finset ℤ) : ℂ :=
  cutDiscrepancy p n (restrictBox φ n) (X n) (box n \ D)

theorem discrepancy_eq (X : Family) (n : ℕ) :
    discrepancy p φ X n D =
      (psi p φ D n (X n) - psi p φ D n 1 * expect p n (box n \ D) (X n)) *
        ((W p n (box n \ D)).trace / (W p n (box n)).trace) := by
  let S := box n \ D
  change psi p φ D n (X n) * (W p n S).trace / (W p n (box n)).trace -
    psi p φ D n 1 * (W p n S * X n).trace / (W p n (box n)).trace =
    (psi p φ D n (X n) - psi p φ D n 1 * ((W p n S * X n).trace / (W p n S).trace)) *
      ((W p n S).trace / (W p n (box n)).trace)
  have h := (W_pos p n S).trace_pos.ne'
  have h' := (W_pos p n (box n)).trace_pos.ne'
  field_simp

theorem partition_ratio_bound (n : ℕ) :
    ‖(W p n (box n \ D)).trace / (W p n (box n)).trace‖ ≤ cutBound p ^ D.card := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (W_pos p n (box n)).trace_pos.ne')]
  exact Cut.trace_norm_le_smul (W_pos ..) (W_sdiff_le p n (box n) D)
    (pow_nonneg (zero_le_one.trans (one_le_cutBound p)) _)

variable {p φ D} {X : Family} {l r : ℤ} {k b : ℕ}

namespace IsKMS

variable (hφ : IsKMS p φ) (hβ : 0 < p.β)
include hφ hβ

theorem tendsto_cutForm_cyclic (hl : l ∈ box k) (hr : r ∈ box k)
    (hlD : l ∈ D) (hrD : r ∈ D) {B : Mat k} (hb : B ∈ supp k (Set.Ioc l r))
    (Z : Mat k) :
    Tendsto (fun n => cutForm p φ D k n (B*Z) -
      cutForm p φ D k n (Z * conj p (-(p.β:ℂ)) k (coreTerms D l r) B))
      atTop (𝓝 0) := by
  have hB : Local (liftBox k B) := ⟨k, liftBox_local k B⟩
  have hZ : Local (liftBox k Z) := ⟨k, liftBox_local k Z⟩
  refine (hφ.tendsto_psi_cyclic hβ D hB hZ).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [cutForm_apply p φ D hn, map_mul, liftBox_apply hn,
    boxInclusion_conj_core p _ hn hl hr hlD hrD hb]

theorem tendsto_cutForm_gibbs (hl : l ∈ box k) (hr : r ∈ box k)
    (hlD : l ∈ D) (hrD : r ∈ D) {A : Mat k} (ha : A ∈ supp k (Set.Ioc l r)) :
    Tendsto (fun n => cutForm p φ D k n A -
      cutForm p φ D k n 1 * expect p k (coreTerms D l r) A) atTop (𝓝 0) := by
  let J := coreTerms D l r
  have hK : H p k J ∈ supp k (Set.Ioc l r) := H_mem p (coreTerms_mem D l r)
  refine kms_approx_on (S := (supp k (Set.Ioc l r) : Set (Mat k)))
    (expect p k J) (conj p (-(p.β:ℂ)) k J) ?_ (cutForm p φ D k) ?_ ha
  · intro F hF Y hy
    refine (supp_gibbs_unique (β := p.β) F hK (H_self p k J) ?_ hy).trans (mul_comm _ _)
    intro B hb Z hz
    rw [← conj_imaginaryEvolve p k J]
    exact hF B hb Z hz
  · intro B hb Z _
    exact hφ.tendsto_cutForm_cyclic hβ hl hr hlD hrD hb Z

theorem tendsto_psi_gibbs (hx : LocalAt b X)
    (hl : l < -(b:ℤ)) (hr : (b:ℤ) ≤ r) (hlD : l ∈ D) (hrD : r ∈ D) :
    Tendsto (fun n => psi p φ D n (X n) -
      psi p φ D n 1 * expect p n (box n \ D) (X n)) atTop (𝓝 0) := by
  let k := b + l.natAbs + r.natAbs
  have hk : b ≤ k := by unfold k; omega
  have hlk : l ∈ box k := by rw [mem_box]; unfold k; omega
  have hrk : r ∈ box k := by rw [mem_box]; unfold k; omega
  have hxk : X k ∈ supp k (Set.Ioc l r) := by
    refine supp_mono ?_ (hx.mem k hk)
    intro i hi
    have hi' := mem_box.mp hi
    rw [Set.mem_Ioc]
    omega
  refine (hφ.tendsto_cutForm_gibbs hβ hlk hrk hlD hrD hxk).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [cutForm_apply p φ D hn, cutForm_apply p φ D hn, map_one,
    ← boxInclusion_expect_core p hn hlk hrk hlD hrD hxk, (hx.mono hk).boxInclusion_eq hn]

/-- A cut to either side makes the discrepancy vanish in the limit. -/
theorem tendsto_discrepancy (hx : LocalAt b X)
    (hl : l < -(b:ℤ)) (hr : (b:ℤ) ≤ r) (hlD : l ∈ D) (hrD : r ∈ D) :
    Tendsto (fun n => discrepancy p φ X n D) atTop (𝓝 0) := by
  have ht := (hφ.tendsto_psi_gibbs hβ hx hl hr hlD hrD).norm.mul_const (cutBound p ^ D.card)
  rw [norm_zero, zero_mul] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [discrepancy_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (partition_ratio_bound p D n) (norm_nonneg _)

theorem tendsto_discrepancy_empty (h1 : φ 1 = 1) (hx : Local X) :
    Tendsto (fun n => discrepancy p φ X n ∅) atTop
      (𝓝 (φ (ofQuasi hx.quasi) - state p (ofQuasi hx.quasi))) := by
  have ht := (hφ.tendsto_psi_empty hβ hx).sub
    ((hφ.tendsto_psi_empty hβ Local.one).mul (hx.quasi.tendsto_state p))
  rw [ofQuasi_one, h1, one_mul] at ht
  exact ht.congr fun n => by
    rw [discrepancy_eq, Finset.sdiff_empty, div_self (W_pos p n (box n)).trace_pos.ne', mul_one]
    rfl

end IsKMS

end Hubbard.Line

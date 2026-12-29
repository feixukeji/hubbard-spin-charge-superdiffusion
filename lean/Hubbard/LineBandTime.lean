module

public import Hubbard.LineMomentumTime

/-!
# Uniform localized estimates for displaced products

The support of the finite displacement array fixes a common interval
before any time integration. The bound is uniform on each compact
nonnegative time interval, with no restriction on its length.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open CARTrace

variable (p : Model) (D : Finset ℤ) (v : ℤ → ℂ) {A B : ChainAlg}

theorem continuous_bandProduct_integral (A B : ChainAlg) :
    Continuous (fun t => bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B)) := by
  have h : Continuous (fun t => ∫ s in (0:ℝ)..t, flow p s A) :=
    intervalIntegral.continuous_primitive (fun a b =>
      (continuous_flow p A).intervalIntegrable a b) 0
  exact continuous_finsetSum D fun i _ =>
    (h.mul ((continuous_translate i).comp (continuous_flow p B))).const_smul (v i)

theorem bandProduct_uniform_approx (ha : A ∈ evenAlg annihilate (around 0 1))
    (hb : B ∈ evenAlg annihilate (around 0 1)) (T : ℝ) :
    ∃ a b M, ∀ t ∈ Set.Icc 0 T, LR.Approx a b M
      (bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B)) := by
  let d := D.sup Int.natAbs
  let E := fun t => Real.exp (8 * Real.exp 1 * |t| - 1)
  let L := fun t => max (‖A‖ * |t| * ‖B‖)
    (‖A‖ * E t * |t| * ‖B‖ + ‖A‖ * |t| * (‖B‖ * E t))
  refine ⟨-1-d, 1+d, ∑ r ∈ D, ‖v r‖ * L T, fun t ht => ?_⟩
  have hu : |t| ≤ |T| := by
    rw [abs_of_nonneg ht.1, abs_of_nonneg (ht.1.trans ht.2)]
    exact ht.2
  have hL : L t ≤ L T := by
    unfold L E
    gcongr
  have hab : (0:ℤ)-↑(1:ℕ) ≤ 0+↑(1:ℕ) := by decide
  have hA := LR.integrated_truncations p hab (evenAlg_le ha) t
  have hB := LR.flow_truncations p hab (evenAlg_le hb) t
  apply LR.Approx.sum
  intro i hi
  have hd : i.natAbs ≤ d := Finset.le_sup hi
  exact (((hA.product (hB.shifted i)).approx).mono (by omega) (by omega) hL).smul (v i)

theorem regular_bandProduct_integral (ha : A ∈ evenAlg annihilate (around 0 1))
    (hb : B ∈ evenAlg annihilate (around 0 1)) {T : ℝ} (hT : 0 ≤ T) :
    GNS.Regular p (GNS.ket p
      (bandProduct D v (∫ s in (0:ℝ)..T, flow p s A) (flow p T B))) := by
  obtain ⟨a,b,M,h⟩ := bandProduct_uniform_approx p D v ha hb T
  exact (h T ⟨hT,le_rfl⟩).regular p

theorem regular_integral_bandProduct (ha : A ∈ evenAlg annihilate (around 0 1))
    (hb : B ∈ evenAlg annihilate (around 0 1)) {T : ℝ} (hT : 0 ≤ T) :
    GNS.Regular p (GNS.ket p
      (∫ t in (0:ℝ)..T, bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B))) := by
  obtain ⟨a,b,M,h⟩ := bandProduct_uniform_approx p D v ha hb T
  exact regular_ket_integral p hT (continuous_bandProduct_integral p D v A B) h

theorem momentumNorm_integral_bandProduct_le (ha : A ∈ evenAlg annihilate (around 0 1))
    (hb : B ∈ evenAlg annihilate (around 0 1)) {T C : ℝ} (hT : 0 ≤ T) (k : ℝ)
    (h : ∀ t ∈ Set.Icc 0 T, momentumNorm p k
      (bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B)) ≤ C) :
    momentumNorm p k
      (∫ t in (0:ℝ)..T, bandProduct D v (∫ s in (0:ℝ)..t, flow p s A) (flow p t B)) ≤ C*T := by
  obtain ⟨a,b,M,hm⟩ := bandProduct_uniform_approx p D v ha hb T
  exact momentumNorm_integral_le p k hT (continuous_bandProduct_integral p D v A B) hm h

end Hubbard.Line

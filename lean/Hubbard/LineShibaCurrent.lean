module

public import Hubbard.LineShiba
public import Hubbard.KuboTransform

/-!
# Particle–hole duality for infinite-chain observables and response

The CAR substitution preserves each local algebra, exchanges spin
and charge densities and currents, and carries the full infinite-volume
spectral measures and the Kubo response into one another.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Hubbard.Line

open CARTrace Fock

theorem shibaEquiv_mem_alg {S : Set ℤ} {a : ChainAlg} (ha : a ∈ alg annihilate S) :
    shibaEquiv a ∈ alg annihilate S := by
  unfold alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, s, rfl⟩ := hx
    have h : annihilate i s ∈ alg annihilate S := CARTrace.gen_mem hi s
    rw [shibaEquiv_annihilate]
    cases s with
    | up => exact h
    | down =>
      rw [Hubbard.shiba]
      split
      · exact neg_mem (star_mem h)
      · exact star_mem h
  | algebraMap z =>
    rw [AlgHomClass.commutes]
    exact (alg annihilate S).algebraMap_mem z
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem shibaEquiv_mem_alg_iff {S : Set ℤ} {a : ChainAlg} :
    shibaEquiv a ∈ alg annihilate S ↔ a ∈ alg annihilate S :=
  ⟨fun h => by simpa only [shibaEquiv_involutive] using shibaEquiv_mem_alg h,
    shibaEquiv_mem_alg⟩

/-- The two embeddings of a finite matrix agree on every CAR generator
and hence on the whole finite Fock algebra. -/
theorem shibaEquiv_boxEmbed (n : ℕ) (A : Mat n) :
    shibaEquiv (boxEmbed n A) = boxEmbed n (Shiba.onBox n A) := by
  have ha : A ∈ alg (annihilator (L := 2*n+1)) Set.univ := by rw [full_car]; trivial
  unfold alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,_,s,rfl⟩ := hx
    rw [boxEmbed_annihilator, shibaEquiv_annihilate, Shiba.onBox_gen]
    cases s <;> cases h : lineParity (pos i) <;>
      simp only [Hubbard.shiba, Shiba.colour, h, ite_true, Bool.false_eq_true, ite_false,
        map_neg, map_star, boxEmbed_annihilator]
  | algebraMap z => simp only [AlgHomClass.commutes]
  | add _ _ _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | star _ _ ha => rw [map_star, map_star, map_star, map_star, ha]

/-- The local spin raising operator becomes a staggered pair creator. -/
theorem shibaEquiv_spin_raise (x : ℤ) :
    shibaEquiv (star (annihilate x .up) * annihilate x .down) =
      if lineParity x then -(star (annihilate x .up) * star (annihilate x .down))
      else star (annihilate x .up) * star (annihilate x .down) := by
  cases h : lineParity x <;> simp [map_star, Hubbard.shiba, h]

@[simp] theorem shibaEquiv_spin_density (x : ℤ) :
    shibaEquiv (densityOp .spin x) = densityOp .charge x := by
  rw [densityOp_eq, densityOp_eq]
  change shibaEquiv (spinZ annihilate x) = charge annihilate x
  rw [← spinZ_shiba annihilate lineParity car_line]
  simp only [spinZ, num, hop, map_smul, map_sub, map_mul, map_star, shibaEquiv_annihilate]

@[simp] theorem shibaEquiv_charge_density (x : ℤ) :
    shibaEquiv (densityOp .charge x) = densityOp .spin x := by
  rw [← shibaEquiv_spin_density, shibaEquiv_involutive]

@[simp] theorem shibaEquiv_spin_current (x : ℤ) :
    shibaEquiv (currentOp .spin x) = currentOp .charge x := by
  rw [currentOp_eq, currentOp_eq]
  change shibaEquiv (spinCurrent annihilate x (x+1)) = chargeCurrent annihilate x (x+1)
  rw [← Hubbard.current_shiba annihilate lineParity car_line (lineParity_adjacent x)]
  simp only [spinCurrent, flux, hop, map_sub, map_smul, map_mul, map_star,
    shibaEquiv_annihilate]

@[simp] theorem shibaEquiv_charge_current (x : ℤ) :
    shibaEquiv (currentOp .charge x) = currentOp .spin x := by
  rw [← shibaEquiv_spin_current, shibaEquiv_involutive]

variable (p : Model)

theorem lineCorr_shiba (x : ℤ) (t : ℝ) :
    lineCorr p .spin x t = lineCorr p.shiba .charge x t := by
  rw [lineCorr_op, lineCorr_op, ← state_shiba p, map_mul, shibaEquiv_flow,
    shibaEquiv_spin_density, shibaEquiv_spin_density]

theorem currentCorr_shiba (x : ℤ) (t : ℝ) :
    currentCorr p .spin x t = currentCorr p.shiba .charge x t := by
  rw [currentCorr, currentCorr, ← state_shiba p, map_mul, shibaEquiv_flow,
    shibaEquiv_spin_current, shibaEquiv_spin_current]

theorem currentCorrC_shiba (x : ℤ) :
    currentCorrC p .spin x = currentCorrC p.shiba .charge x :=
  complex_eq_of_real_eq (entire_currentCorrC p .spin x)
    (entire_currentCorrC p.shiba .charge x)
    (fun t => by rw [currentCorrC_real, currentCorrC_real, currentCorr_shiba])

theorem totalCorr_shiba : totalCorr p .spin = totalCorr p.shiba .charge := by
  funext t
  simp only [totalCorr, currentCorr_shiba]

theorem currentBochner_shiba :
    (currentBochner p .spin).measure = (currentBochner p.shiba .charge).measure := by
  refine ((totalCorr_positive p .spin).bochner_unique_even (continuous_totalCorr p .spin)).unique
    ⟨(currentBochner p .spin).finite, currentBochner_even p .spin,
      (currentBochner p .spin).correlation_representation⟩
    ⟨(currentBochner p.shiba .charge).finite, currentBochner_even p.shiba .charge, ?_⟩
  rw [totalCorr_shiba]
  exact (currentBochner p.shiba .charge).correlation_representation

theorem totalDuhamel_shiba : totalDuhamel p .spin = totalDuhamel p.shiba .charge := by
  funext t
  simp only [totalDuhamel, stripAverage, sumOrbit_current, currentCorrC_shiba, Model.shiba_beta]

theorem kuboResponse_shiba (a ε ξ : ℝ) :
    kuboResponse p .spin a ε ξ = kuboResponse p.shiba .charge a ε ξ := by
  rw [kuboResponse, kuboResponse, totalDuhamel_shiba, Model.shiba_beta]

theorem regularConductivity_shiba (a ε : ℝ) :
    regularConductivity p.β a (currentBochner p .spin).measure ε =
      regularConductivity p.shiba.β a (currentBochner p.shiba .charge).measure ε := by
  rw [currentBochner_shiba, Model.shiba_beta]

end Hubbard.Line


module

public import Hubbard.TraceContractLp
public import Hubbard.TraceSolution

/-! # Finite moments uniformly over a family of random variables -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Hubbard

variable {α β J I E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

def AllMoments (μ : Measure α) (X : J → α → E) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j, eLpNorm (X j) (↑(2*n) : ℝ≥0∞) μ ≤ C

namespace AllMoments

variable {μ : Measure α} {ν : Measure β} {X Y : J → α → E}

theorem mem (h : AllMoments μ X) (j : J) (n : ℕ) (hn : 1 ≤ n) :
    MemLp (X j) (↑(2*n) : ℝ≥0∞) μ := by
  obtain ⟨_,hc,h⟩ := h n hn
  exact lt_of_le_of_lt (h j) (lt_top_iff_ne_top.mpr hc)

theorem meas (h : AllMoments μ X) (j : J) : AEStronglyMeasurable (X j) μ :=
  (h.mem j 1 le_rfl).aestronglyMeasurable

theorem integrable [IsFiniteMeasure μ] (h : AllMoments μ X) (j : J) : Integrable (X j) μ :=
  (h.mem j 1 le_rfl).integrable (by norm_num)

theorem integral_le [NormedSpace ℝ E] [IsProbabilityMeasure μ] (h : AllMoments μ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖∫ ω, X j ω ∂μ‖ ≤ C := by
  obtain ⟨C,hc,h'⟩ := h 1 le_rfl
  refine ⟨C.toReal,ENNReal.toReal_nonneg,fun j => (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← lpNorm_one_eq_integral_norm (h.meas j)]
  exact ENNReal.toReal_mono hc ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans (h' j))

theorem of_lpNorm (h : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ j,
    MemLp (X j) (↑(2*n) : ℝ≥0∞) μ ∧ lpNorm (X j) (↑(2*n) : ℝ≥0∞) μ ≤ C) :
    AllMoments μ X := by
  intro n hn
  obtain ⟨C,hC⟩ := h n hn
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun j => ?_⟩
  rw [← ofReal_lpNorm (hC j).1]
  exact ENNReal.ofReal_le_ofReal (hC j).2

theorem fixed {f : α → E} (h : ∀ n : ℕ, 1 ≤ n → MemLp f (↑(2*n) : ℝ≥0∞) μ) :
    AllMoments μ (fun _ : J => f) :=
  fun n hn => ⟨_,(h n hn).eLpNorm_ne_top,fun _ => le_rfl⟩

theorem const [IsFiniteMeasure μ] (x : E) : AllMoments μ (fun _ : J => fun _ => x) :=
  fixed fun _ _ => memLp_const _

theorem bounded [IsProbabilityMeasure μ] {C : ℝ} {x : J → E} (h : ∀ j, ‖x j‖ ≤ C) :
    AllMoments μ (fun j _ => x j) := by
  refine of_lpNorm fun n hn => ⟨C,fun j => ⟨memLp_const _,?_⟩⟩
  rw [lpNorm_const' (by positivity) (by finiteness)]
  simpa [measureReal_def] using h j

theorem reindex (h : AllMoments μ X) (u : I → J) : AllMoments μ (fun i => X (u i)) := by
  intro n hn
  obtain ⟨C,hc,h⟩ := h n hn
  exact ⟨C,hc,fun i => h (u i)⟩

theorem pull (h : AllMoments μ X) {f : β → α} (hf : MeasurePreserving f ν μ) :
    AllMoments ν (fun j ω => X j (f ω)) := by
  intro n hn
  obtain ⟨C,hc,h'⟩ := h n hn
  exact ⟨C,hc,fun j => (eLpNorm_comp_measurePreserving (h.meas j) hf).le.trans (h' j)⟩

theorem fst [SFinite μ] [IsProbabilityMeasure ν] (h : AllMoments μ X) :
    AllMoments (μ.prod ν) (fun j ω => X j ω.1) :=
  h.pull measurePreserving_fst

theorem snd [IsProbabilityMeasure ν] [SFinite μ] (h : AllMoments μ X) :
    AllMoments (ν.prod μ) (fun j ω => X j ω.2) :=
  h.pull measurePreserving_snd

theorem mono {Y : J → α → F} (h : AllMoments μ X) (hm : ∀ j, AEStronglyMeasurable (Y j) μ)
    (he : ∀ j, ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ ‖X j ω‖) : AllMoments μ Y := by
  intro n hn
  obtain ⟨C,hc,h'⟩ := h n hn
  exact ⟨C,hc,fun j => (eLpNorm_mono_ae (hm j) (he j)).trans (h' j)⟩

theorem norm (h : AllMoments μ X) : AllMoments μ (fun j ω => ‖X j ω‖) :=
  h.mono (fun j => (h.meas j).norm) (fun _ => ae_of_all _ fun _ => by simp)

theorem congr (h : AllMoments μ X) (he : ∀ j, X j =ᵐ[μ] Y j) : AllMoments μ Y := by
  intro n hn
  obtain ⟨C,hc,h'⟩ := h n hn
  exact ⟨C,hc,fun j => (eLpNorm_congr_ae (he j)).symm.le.trans (h' j)⟩

theorem add (h : AllMoments μ X) (k : AllMoments μ Y) :
    AllMoments μ (fun j ω => X j ω + Y j ω) := by
  intro n hn
  obtain ⟨C,hc,h'⟩ := h n hn
  obtain ⟨D,hd,k'⟩ := k n hn
  have hp : (1:ℝ≥0∞) ≤ ↑(2*n:ℕ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  exact ⟨C+D,ENNReal.add_ne_top.mpr ⟨hc,hd⟩,fun j =>
    (eLpNorm_add_le hp).trans (add_le_add (h' j) (k' j))⟩

theorem neg (h : AllMoments μ X) : AllMoments μ (fun j ω => -X j ω) :=
  h.mono (fun j => (h.meas j).neg) (fun _ => ae_of_all _ fun _ => by simp)

theorem sub (h : AllMoments μ X) (k : AllMoments μ Y) :
    AllMoments μ (fun j ω => X j ω - Y j ω) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type*} (s : Finset ι) {Z : ι → J → α → E}
    (h : ∀ i ∈ s, AllMoments μ (Z i)) :
    AllMoments μ (fun j ω => ∑ i ∈ s, Z i j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fixed fun _ _ => by simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {𝕜 : Type*} [NormedRing 𝕜] {U V : J → α → 𝕜}

theorem mul (h : AllMoments μ U) (k : AllMoments μ V) :
    AllMoments μ (fun j ω => U j ω * V j ω) := by
  intro n hn
  obtain ⟨C,hc,h'⟩ := h (2*n) (by omega)
  obtain ⟨D,hd,k'⟩ := k (2*n) (by omega)
  let _ : ENNReal.HolderTriple (↑(2*(2*n):ℕ)) (↑(2*(2*n):ℕ)) (↑(2*n:ℕ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact TraceSystem.Contract.holder_double _
  exact ⟨C*D,ENNReal.mul_ne_top hc hd,fun j =>
    (eLpNorm_smul_le_mul_eLpNorm (h.meas j) (k.meas j)).trans (mul_le_mul' (h' j) (k' j))⟩

theorem pow [IsFiniteMeasure μ] (h : AllMoments μ U) (n : ℕ) :
    AllMoments μ (fun j ω => U j ω ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

end AllMoments
end Hubbard

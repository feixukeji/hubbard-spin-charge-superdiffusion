module

public import Hubbard.CurrentAverage
public import Hubbard.MicroscopicTests

/-!
# From an integer cutoff family to both real-scale current tests

The direct test uses the next larger cutoff at time T/η. The averaged
test uses the integer part of R, so monotonicity only has to be applied
to the increasing envelope of the current integral.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : ℝ → V}

/-- Bounds on one density at one spatial scale. The last condition is on
a finite increment, without any generator or averaged test data. -/
structure ScaleBounds (F : CurrentFlow j) (η b C N : ℝ) (Y : V) : Prop where
  continuous : Continuous (fun s => F.U s Y)
  size : ‖Y‖ ≤ C * Real.sqrt N
  overlap : ∀ s : ℝ, |s| ≤ η*N → 2*b ≤ inner ℝ (F.U s Y) (j 0)
  increment : ‖F.U (η*N) Y - Y‖ * Real.sqrt N ≤ C * Real.sqrt (Estar (diffusion j) N)

namespace ScaleBounds
variable {F : CurrentFlow j} {η b C N : ℝ} {Y : V}

def loss (η C : ℝ) : ℝ := max C (max (C * Real.sqrt (2/η)) (Real.sqrt 8 * (C/η)))

theorem loss_ge : C ≤ loss η C := le_max_left _ _

theorem direct (h : ScaleBounds F η b C N Y) (hb : 0 < b) (hc : 0 < C)
    (he : 0 < η) {T : ℝ} (hT : η ≤ T) (h₁ : T/η ≤ N) (h₂ : N ≤ T/η+1) :
    Nonempty (DirectCurrentTestVector j b (loss η C) T) := by
  refine ⟨⟨Y,h.size.trans ?_,?_⟩⟩
  · have hN : N ≤ 2/η * T := by
      have ht : 1 ≤ T/η := (one_le_div he).mpr hT
      calc
        _ ≤ T/η + 1 := h₂
        _ ≤ T/η + T/η := by linarith
        _ = _ := by ring
    have hle : C * Real.sqrt (2/η) ≤ loss η C :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) hc.le).trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2/η), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
  · intro s hs
    rw [F.move_current]
    refine (show b ≤ 2*b by linarith).trans (h.overlap _ ?_)
    rw [abs_neg, abs_of_nonneg hs.1, mul_comm]
    exact hs.2.trans ((div_le_iff₀ he).mp h₁)

variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem endpoint_bound (h : ScaleBounds F η b C N Y) (he : 0 < η) (hn : 0 < N) :
    ‖F.endpoint (η*N) Y‖ * Real.sqrt (N^3) ≤
      (C/η) * Real.sqrt (Estar (diffusion j) N) := by
  rw [CurrentFlow.endpoint, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    show N^3 = N^2 * N by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  calc
    _ = (‖F.U (η*N) Y - Y‖ * Real.sqrt N)/η := by field_simp
    _ ≤ (C * Real.sqrt (Estar (diffusion j) N))/η := div_le_div_of_nonneg_right h.increment he.le
    _ = _ := by ring

def averaged (h : ScaleBounds F η b C N Y) (he : 0 < η) (hc : 0 < C) (hn : 0 < N)
    {R : ℝ} (h₁ : N ≤ R) (h₂ : R ≤ 2*N) :
    AveragedCurrentTestVectors j b (loss η C) R where
  G := F.average (η*N) Y
  F := F.endpoint (η*N) Y
  G_norm_le := ((F.average_norm (mul_pos he hn) Y).trans h.size).trans
    (mul_le_mul loss_ge (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _) (hc.le.trans loss_ge))
  G_overlap := F.average_overlap (mul_pos he hn) h.continuous (fun s hs =>
    h.overlap s ((abs_of_nonneg hs.1).le.trans hs.2))
  F_bound := by
    have hh : R^3 ≤ 8*N^3 := by
      exact (pow_le_pow_left₀ (hn.le.trans h₁) h₂ 3).trans_eq (by ring)
    have he' := Real.sqrt_le_sqrt (F.orbit.motion.Estar_mono hn.le h₁)
    have hle : Real.sqrt 8 * (C/η) ≤ loss η C :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    calc
      _ ≤ ‖F.endpoint (η*N) Y‖ * Real.sqrt (8*N^3) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (norm_nonneg _)
      _ = Real.sqrt 8 * (‖F.endpoint (η*N) Y‖ * Real.sqrt (N^3)) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8), mul_left_comm]
      _ ≤ Real.sqrt 8 * ((C/η) * Real.sqrt (Estar (diffusion j) N)) :=
        mul_le_mul_of_nonneg_left (h.endpoint_bound he hn) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul hle he' (Real.sqrt_nonneg _) (hc.le.trans loss_ge)
  skew := fun s _ => (F.average_generator h.continuous (η*N)).skew s

/-- Both actual test vectors are determined by the same cutoff family. -/
def vectors (F : CurrentFlow j) (Y : ℕ → V) (he : 0 < η) (hb : 0 < b) (hc : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, ScaleBounds F η b C n (Y n)) :
    MicroscopicCurrentVectorInput j := by
  let N := (eventually_atTop.mp h).choose
  have hN : ∀ n ≥ N, ScaleBounds F η b C n (Y n) := (eventually_atTop.mp h).choose_spec
  refine ⟨b,hb,loss η C,hc.trans_le loss_ge,(N:ℝ)+2,by positivity,?_,?_⟩
  · filter_upwards [eventually_ge_atTop η, eventually_ge_atTop ((N:ℝ)*η)] with T ht hT
    have hn := Nat.le_ceil (T/η)
    have hN' : N ≤ ⌈T/η⌉₊ := by exact_mod_cast (((le_div_iff₀ he).mpr hT).trans hn)
    exact (hN _ hN').direct hb hc he ht hn
      (Nat.ceil_lt_add_one (div_nonneg (he.le.trans ht) he.le)).le
  · intro R hR
    have h₀ := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 ≤ R)
    have h₁ := Nat.lt_floor_add_one R
    have hN' : N ≤ ⌊R⌋₊ := by exact_mod_cast (show (N:ℝ) ≤ (⌊R⌋₊:ℝ) by linarith)
    have hn : 0 < (⌊R⌋₊:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact ⟨(hN _ hN').averaged he hc hn h₀ (by linarith)⟩

end ScaleBounds
end Hubbard

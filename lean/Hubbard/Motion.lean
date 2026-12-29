/-
Portions adapted from Conseq.lean and Conseq3.lean in feixukeji/heisenberg-spin-superdiffusion.
Copyright 2026 Xulei Sun. Released under the Apache License 2.0.
Modified for the finite-temperature Hubbard estimates and Lean 4.36.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Running maxima and time averages (Sections 2.4 and 4.4)

The estimates in this file use only kinematics. In particular, the bound
on the current norm need not be the infinite-temperature Heisenberg value.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Hubbard

/-- `E(t) = t D(t)` -/
def tD (D : ℝ → ℝ) (t : ℝ) : ℝ := t * D t
/-- `E^*(T) = max_{0 ≤ t ≤ T} E(t)` -/
noncomputable def Estar (D : ℝ → ℝ) (T : ℝ) : ℝ := sSup (tD D '' Set.Icc 0 T)
/-- `D^*(T) = max_{0 ≤ t ≤ T} D(t)` -/
noncomputable def Dstar (D : ℝ → ℝ) (T : ℝ) : ℝ := sSup (D '' Set.Icc 0 T)

/-- The kinematic properties of the diffusion function, with `D(0) = 0`.
The current test at large scales is a separate hypothesis in `Criterion`. -/
structure Motion (D : ℝ → ℝ) : Prop where
  continuous : Continuous D
  zero : D 0 = 0
  nonneg : ∀ t, 0 ≤ t → 0 ≤ D t
  quad : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t → tD D t ≤ K * t ^ 2
  sub : ∀ s t, 0 ≤ s → 0 ≤ t →
    Real.sqrt (tD D (s + t)) ≤ Real.sqrt (tD D s) + Real.sqrt (tD D t)
  rev : ∀ s t, 0 ≤ s → 0 ≤ t →
    Real.sqrt (tD D s) ≤ Real.sqrt (tD D (s + t)) + Real.sqrt (tD D t)

variable {D : ℝ → ℝ}

namespace Motion

lemma cont (h : Motion D) : Continuous (tD D) := continuous_id.mul h.continuous

lemma E_nonneg (h : Motion D) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tD D t := mul_nonneg ht (h.nonneg t ht)
lemma E_zero : tD D 0 = 0 := by simp [tD]

lemma bdd (h : Motion D) (T : ℝ) : BddAbove (tD D '' Set.Icc 0 T) :=
  (isCompact_Icc.image h.cont).bddAbove

lemma le_Estar (h : Motion D) {t T : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) : tD D t ≤ Estar D T :=
  le_csSup (h.bdd T) ⟨t, ⟨h0, h1⟩, rfl⟩

lemma Estar_le {T c : ℝ} (hT : 0 ≤ T) (hc : ∀ t, 0 ≤ t → t ≤ T → tD D t ≤ c) : Estar D T ≤ c := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact hc t ht.1 ht.2

lemma Estar_mono (h : Motion D) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) : Estar D S ≤ Estar D T :=
  Estar_le hS fun _ h0 h1 => h.le_Estar h0 (h1.trans hST)

lemma Estar_nonneg (h : Motion D) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ Estar D T :=
  (h.E_nonneg le_rfl).trans (h.le_Estar le_rfl hT)

lemma exists_max (h : Motion D) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ tD D t = Estar D T := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) h.cont.continuousOn
  refine ⟨t, ht.1, ht.2, le_antisymm (h.le_Estar ht.1 ht.2) (Estar_le hT fun s h0 h1 => ?_)⟩
  exact hmax ⟨h0, h1⟩

theorem Dstar_isGreatest (h : Motion D) {T : ℝ} (hT : 0 ≤ T) :
    IsGreatest (D '' Set.Icc 0 T) (Dstar D T) :=
  (isCompact_Icc.image h.continuous).isGreatest_sSup ((Set.nonempty_Icc.mpr hT).image D)

theorem Estar_isGreatest (h : Motion D) {T : ℝ} (hT : 0 ≤ T) :
    IsGreatest (tD D '' Set.Icc 0 T) (Estar D T) :=
  (isCompact_Icc.image h.cont).isGreatest_sSup ((Set.nonempty_Icc.mpr hT).image _)

lemma le_Dstar (h : Motion D) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) : D t ≤ Dstar D T :=
  (h.Dstar_isGreatest (ht.trans htT)).2 ⟨t, ⟨ht, htT⟩, rfl⟩

lemma Dstar_nonneg (h : Motion D) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ Dstar D T :=
  (h.nonneg T hT).trans (h.le_Dstar hT le_rfl)

lemma Estar_le_mul (h : Motion D) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    Estar D S ≤ S * Dstar D T := by
  refine Estar_le hS fun t h0 h1 => ?_
  exact mul_le_mul h1 (h.le_Dstar h0 (h1.trans hST)) (h.nonneg t h0) hS

/-- `(a+b)² ≤ 2a²+2b²` form of the reversed triangle inequality -/
lemma E_le_two (h : Motion D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tD D s ≤ 2 * tD D (s + t) + 2 * tD D t := by
  have h1 := h.rev s t hs ht
  have a := Real.sq_sqrt (h.E_nonneg hs)
  have b := Real.sq_sqrt (h.E_nonneg (add_nonneg hs ht))
  have c := Real.sq_sqrt (h.E_nonneg ht)
  have a0 := Real.sqrt_nonneg (tD D s)
  have h2 := pow_le_pow_left₀ a0 h1 2
  nlinarith [sq_nonneg (Real.sqrt (tD D (s + t)) - Real.sqrt (tD D t))]

lemma E_add_le (h : Motion D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tD D (s + t) ≤ 2 * tD D s + 2 * tD D t := by
  have h1 := h.sub s t hs ht
  have a := Real.sq_sqrt (h.E_nonneg hs)
  have b := Real.sq_sqrt (h.E_nonneg (add_nonneg hs ht))
  have c := Real.sq_sqrt (h.E_nonneg ht)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  nlinarith [sq_nonneg (Real.sqrt (tD D s) - Real.sqrt (tD D t))]

/-- `p(t'), t' = nZ+σ` : iterated subadditivity -/
lemma sqrt_nat_mul (h : Motion D) {Z : ℝ} (hZ : 0 ≤ Z) (n : ℕ) :
    Real.sqrt (tD D (n * Z)) ≤ n * Real.sqrt (tD D Z) := by
  induction n with
  | zero => simp [tD]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * Z = n * Z + Z := by push_cast; ring
    rw [e]
    refine (h.sub _ _ (by positivity) hZ).trans ?_
    push_cast; linarith

/-- `E*(t) ≤ 2 E*(Z) + 2 (t/Z)² E(Z)` -/
lemma Estar_scale (h : Motion D) {t Z : ℝ} (hZ : 0 < Z) (ht : 0 ≤ t) :
    Estar D t ≤ 2 * Estar D Z + 2 * (t / Z) ^ 2 * tD D Z := by
  refine Estar_le ht fun u h0 h1 => ?_
  set n := ⌊u / Z⌋₊ with hn
  set σ := u - n * Z with hσ
  have hn1 : (n : ℝ) * Z ≤ u := by
    have := Nat.floor_le (div_nonneg h0 hZ.le); rwa [← hn, le_div_iff₀ hZ] at this
  have hn2 : u < (n + 1) * Z := by
    have := Nat.lt_floor_add_one (u / Z); rwa [← hn, div_lt_iff₀ hZ] at this
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ Z := by rw [hσ]; linarith
  have e : u = n * Z + σ := by rw [hσ]; ring
  have p1 := h.E_add_le (s := n * Z) (t := σ) (by positivity) hσ0
  rw [← e] at p1
  have p2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.sqrt_nat_mul hZ.le n) 2
  rw [Real.sq_sqrt (h.E_nonneg (by positivity)), mul_pow, Real.sq_sqrt (h.E_nonneg hZ.le)] at p2
  have hnr : (n : ℝ) ≤ t / Z := by rw [le_div_iff₀ hZ]; linarith
  have p3 : (n : ℝ) ^ 2 * tD D Z ≤ (t / Z) ^ 2 * tD D Z := by
    have := h.E_nonneg hZ.le; gcongr
  linarith [h.le_Estar hσ0 hσ1]

/-- Any interval of length `T` controls the maximum over `[0,T]`. -/
theorem any_interval (h : Motion D) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    T / 32 * Estar D T ≤ ∫ t in L..(L + T), tD D t := by
  set I := ∫ t in L..(L + T), tD D t with hI
  have ii : ∀ a b, IntervalIntegrable (tD D) volume a b := fun a b => h.cont.intervalIntegrable a b
  have part : ∀ a b, L ≤ a → a ≤ b → b ≤ L + T → ∫ t in a..b, tD D t ≤ I := fun a b h1 h2 h3 => by
    refine intervalIntegral.integral_mono_interval h1 h2 h3 ?_ (ii _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    exact h.E_nonneg (hL.trans ht.1.le)
  have small : ∀ τ, 0 ≤ τ → τ ≤ T / 2 → T / 8 * tD D τ ≤ I := by
    intro τ h0 h1
    have hc : Continuous fun t => tD D (τ + t) := h.cont.comp (continuous_const.add continuous_id)
    have m := intervalIntegral.integral_mono_on (a := L) (b := L + T - τ) (μ := volume)
      (f := fun _ => tD D τ) (g := fun t => 2 * tD D (τ + t) + 2 * tD D t) (by linarith)
      (by simp) (((hc.const_mul 2).add (h.cont.const_mul 2)).intervalIntegrable _ _)
      (fun t ht => h.E_le_two h0 (hL.trans ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
      ((hc.const_mul 2).intervalIntegrable _ _) ((h.cont.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun t => tD D t) τ] at m
    have p1 := part (τ + L) (τ + (L + T - τ)) (by linarith) (by linarith) (by linarith)
    have p2 := part L (L + T - τ) le_rfl (by linarith) (by linarith)
    have hE := h.E_nonneg h0
    nlinarith
  obtain ⟨τ, h0, h1, h2⟩ := h.exists_max hT.le
  rw [← h2]
  have s1 := small (τ / 2) (by linarith) (by linarith)
  have s2 := h.E_add_le (s := τ / 2) (t := τ / 2) (by linarith) (by linarith)
  rw [add_halves] at s2
  nlinarith

lemma dyadic_average (h : Motion D) {t : ℝ} (ht : 0 < t) :
    Estar D t / (64 * t) ≤ 1 / t * ∫ s in t..(2 * t), D s := by
  have hav := h.any_interval ht.le ht
  rw [← two_mul] at hav
  have hle : t ≤ 2 * t := by linarith
  have hiD : IntervalIntegrable D volume t (2 * t) :=
    h.continuous.intervalIntegrable _ _
  have hm : ∫ s in t..(2 * t), tD D s ≤ ∫ s in t..(2 * t), 2 * t * D s := by
    refine intervalIntegral.integral_mono_on hle (h.cont.intervalIntegrable _ _)
      (hiD.const_mul _) fun s hs => ?_
    have := h.nonneg s (ht.le.trans hs.1)
    unfold tD; gcongr; exact hs.2
  rw [intervalIntegral.integral_const_mul] at hm
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) ht]
  linarith [hav.trans hm]

lemma avg_ge (h : Motion D) {t : ℝ} (ht : 0 < t) :
    D t / 64 ≤ 1 / t * ∫ s in t..(2 * t), D s := by
  refine le_trans ?_ (h.dyadic_average ht)
  rw [le_div_iff₀ (by positivity)]
  have hm := h.le_Estar ht.le (le_refl t)
  unfold tD at hm
  linarith

end Motion
end Hubbard

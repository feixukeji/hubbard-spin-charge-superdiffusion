module

public import Hubbard.RingPairSlot
public import Hubbard.RingTransferSplit
public import Hubbard.RingTransfer

/-!
# The finite ring transfer and the replica generator

The estimate is entrywise and uniform in the truncation of the counters.
The matrix dimension is therefore absent from the one-step estimate.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line Finset

variable (p : Model) {k K : ℕ} {I : Type} [DecidableEq I]

def generator (p : Model) (K : ℕ) (s : Slots) (b : Bool) :=
  TraceReplica.gen (fun i : Fin s.length => drift K (s.get i).isNone p b)
    (fun i => replicaNoise K (s.get i).isNone b)

def aggregate (x y : Fin k → I) (U : Fin k → ℂ) (V : Fin k → Fin k → ℂ) :=
  (∑ i, U i * ∏ j ∈ univ.erase i, if x j = y j then (1 : ℂ) else 0) +
    ∑ i, ∑ j with i < j, V i j * ∏ t ∈ (univ.erase i).erase j,
      if x t = y t then (1 : ℂ) else 0

theorem aggregate_bound (x y : Fin k → I) {U : Fin k → ℂ} {V : Fin k → Fin k → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, ‖U i‖ ≤ C) (hv : ∀ i j, i < j → ‖V i j‖ ≤ C) :
    ‖aggregate x y U V‖ ≤ C * ((k:ℝ)+1)^2 := by
  have h (z : ℂ) (hz : ‖z‖ ≤ C) (t : Finset (Fin k)) :
      ‖z * ∏ j ∈ t, if x j = y j then (1:ℂ) else 0‖ ≤ C := by
    rw [norm_mul,norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hz
    refine (prod_le_prod₀ (g := fun _ => 1) (fun _ _ => norm_nonneg _)
      (fun i _ => by split <;> simp)).trans_eq ?_
    simp
  rw [aggregate]
  refine (norm_add_le ..).trans ((add_le_add ((norm_sum_le ..).trans
    (sum_le_sum fun i _ => h _ (hu i) _)) ((norm_sum_le ..).trans (sum_le_sum fun i _ =>
      (norm_sum_le ..).trans (sum_le_sum fun j hj => h _ (hv i j (mem_filter.mp hj).2) _)))).trans ?_)
  have ht (i : Fin k) (_ : i ∈ univ) :
      (∑ _j : Fin k with i < _j, C) ≤ k*C := by
    rw [sum_const,nsmul_eq_mul]
    have ha : (univ.filter (fun j => i < j)).card ≤ k := by
      simpa using card_le_univ (univ.filter (fun j => i < j))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hC
  refine (add_le_add le_rfl (sum_le_sum ht)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k)]

theorem aggregate_sub (x y : Fin k → I) (U U' : Fin k → ℂ) (V V' : Fin k → Fin k → ℂ) :
    aggregate x y U V - aggregate x y U' V' =
      aggregate x y (fun i => U i-U' i) (fun i j => V i j-V' i j) := by
  simp only [aggregate,sub_mul,sum_sub_distrib]
  abel

def contraction (K : ℕ) (z z' b : Bool) (x y x' y' : Level K) :=
  ∑ a, replicaNoise K z b a x y * replicaNoise K z' b a x' y'

theorem generator_entry (s : Slots) (b : Bool) (x y : Fin s.length → Level K) :
    generator p K s b x y =
      aggregate x y (fun i => drift K (s.get i).isNone p b (x i) (y i))
        (fun i j => contraction K (s.get i).isNone (s.get j).isNone b (x i) (y i) (x j) (y j)) := by
  simp only [generator,TraceReplica.gen_apply,Matrix.one_apply,aggregate,contraction]

theorem transfer_entry (n : ℕ) [NeZero n] (s : Slots) (b : Bool) (x y : Fin s.length → Level K) :
    transfer (together (programs K s)) p n b x y =
      aggregate x y (fun i => transfer (programs K s i) p n b (x i) (y i))
        (fun i j => twoMass (localStep p n b)
          (programs K s i (x i) (y i)) (programs K s j (x j) (y j))) := by
  refine oneMass_together (programs K s) x y (fun i => empty_counter _ _) ?_
    (fun i => counter_well _ _) (localStep p n b) ?_
  · intro i a
    rw [programs,counter_zero _ _ _ _ rfl,ite_eq_left rfl]
  · intro t ht
    rw [localStep,blockEntry,ite_eq_right ht,mul_zero]

private def constants (p : Model) :=
  1 + (∑ b : Bool, ∑ i, ∑ j, ‖RingLocalGenerator.target p b i j‖) +
    ∑ a : RingCrossGenerator.α, ∑ b : RingCrossGenerator.α, ‖RingCrossGenerator.coefficient a b‖

theorem generator_bound :
    ∃ C ≥ (1:ℝ), ∀ (K : ℕ) (s : Slots) (b : Bool) (x y : Fin s.length → Level K),
      ‖generator p K s b x y‖ ≤ C * ((s.length:ℝ)+1)^2 := by
  have hs {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (i : α) :
      f i ≤ ∑ j, f j := single_le_sum (fun i _ => hf i) (mem_univ i)
  have h : (1:ℝ) ≤ constants p := by
    unfold constants
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₀ := zero_le_one.trans h
  refine ⟨_,h,?_⟩
  intro K s b x y
  rw [generator_entry]
  refine aggregate_bound x y h₀ ?_ ?_
  · intro i
    rw [drift,Matrix.of_apply]
    split
    · unfold constants
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      refine le_trans ?_ (hs _ (by intros; positivity) b)
      refine le_trans ?_ (hs _ (by intros; positivity) (x i).2)
      exact hs (fun j => ‖RingLocalGenerator.target p b (x i).2 j‖) (fun _ => norm_nonneg _) (y i).2
    · rwa [norm_zero]
  intro i j _
  rw [contraction,noise_pair]
  split
  · split
    · rwa [norm_zero]
    unfold constants
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (hs _ (by intros; positivity) (diagSlot (s.get i).isNone (x i).2 (y i).2))
    exact hs (fun a => ‖RingCrossGenerator.coefficient (diagSlot (s.get i).isNone (x i).2 (y i).2) a‖)
      (fun _ => norm_nonneg _) (diagSlot (s.get j).isNone (x j).2 (y j).2)
  · rwa [norm_zero]

theorem transfer_limit (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ∀ (K : ℕ) (s : Slots) (b : Bool) (x y : Fin s.length → Level K),
      ‖transfer (together (programs K s)) p n b x y - generator p K s b x y‖ ≤
        C * ((s.length:ℝ)+1)^2 / ((2*n:ℕ):ℝ) := by
  obtain ⟨C,hC,h₁⟩ := transfer_counter_limit p hh hβ hu
  obtain ⟨D,hD,h₂⟩ := transfer_pair_limit p hh
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  intro n inst hn K s b x y
  rw [transfer_entry,generator_entry,aggregate_sub,← div_mul_eq_mul_div]
  refine aggregate_bound x y (by positivity) ?_ ?_
  · intro i
    exact (h₁ n hn K _ _ b (x i) (y i)).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  · intro i j hij
    have hr : s.length-(i.val+1) ≠ s.length-(j.val+1) := by omega
    exact (h₂ n hn K _ _ hr _ _ b (x i) (y i) (x j) (y j)).trans
      (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))

end Hubbard.RingSeries

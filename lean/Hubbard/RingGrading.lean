module

public import Hubbard.RingGenerator

/-!
# Homogeneous matrices on the truncated Taylor counters

The tensor generator raises the sum of the counters by exactly two.
Between fixed coefficient indices its exponential thus has at most one
nonzero term. This also applies after adding a multiple of the drift.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Finset Line

variable {K m : ℕ}
abbrev States (K m : ℕ) := Fin m → Level K

def level (x : States K m) := ∑ i, (x i).1.val

def Raises (d : ℕ) (M : Matrix (States K m) (States K m) ℂ) : Prop :=
  ∀ x y, level x + d ≠ level y → M x y = 0

namespace Raises
variable {d e : ℕ} {M N : Matrix (States K m) (States K m) ℂ}

theorem add (hM : Raises d M) (hN : Raises d N) : Raises d (M+N) := by
  intro x y h
  rw [Matrix.add_apply,hM _ _ h,hN _ _ h,add_zero]

theorem smul (hM : Raises d M) (z : ℂ) : Raises d (z • M) := by
  intro x y h
  rw [Matrix.smul_apply,hM _ _ h,smul_zero]

theorem sum {ι : Type*} {s : Finset ι}
    {X : ι → Matrix (States K m) (States K m) ℂ} (hX : ∀ i ∈ s, Raises d (X i)) :
    Raises d (∑ i ∈ s, X i) := by
  intro x y h
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun i hi => hX i hi _ _ h

theorem one : Raises 0 (1 : Matrix (States K m) (States K m) ℂ) := by
  intro x y h
  exact Matrix.one_apply_ne (by rintro rfl; simp at h)

theorem mul (hM : Raises d M) (hN : Raises e N) : Raises (d+e) (M*N) := by
  intro x y h
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun u _ => ?_
  by_cases hu : level x + d = level u
  · rw [hN _ _ (by omega),mul_zero]
  rw [hM _ _ hu,zero_mul]

theorem pow (hM : Raises d M) (j : ℕ) : Raises (d*j) (M^j) := by
  induction j with
  | zero => rw [pow_zero,mul_zero]; exact one
  | succ j ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hM

theorem single (i : Fin m) (A : Matrix (Level K) (Level K) ℂ)
    (ha : ∀ x y, x.1.val + d ≠ y.1.val → A x y = 0) :
    Raises d (TraceTensor.single i A) := by
  intro x y h
  rw [TraceTensor.single_apply]
  by_cases he : ∀ j ∈ univ.erase i, x j = y j
  · have hs : ∑ j ∈ univ.erase i, (x j).1.val = ∑ j ∈ univ.erase i, (y j).1.val :=
      sum_congr rfl fun j hj => by rw [he j hj]
    rw [level,level,← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => (y j).1.val) (mem_univ i),hs] at h
    rw [ha _ _ (by omega),zero_mul]
  · push Not at he
    obtain ⟨j,hj,hne⟩ := he
    rw [prod_eq_zero (f := fun t => (1 : Matrix (Level K) (Level K) ℂ) (x t) (y t))
      hj (Matrix.one_apply_ne hne),mul_zero]

theorem exponential (hM : Raises 2 M) (x y : States K m) (P : ℕ)
    (h : level x + 2*P = level y) :
    NormedSpace.exp M x y = (M^P) x y / (P.factorial:ℂ) := by
  let f := fun j : ℕ => (j.factorial:ℂ)⁻¹ • M^j
  have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  let ev : Matrix (States K m) (States K m) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => Z x y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : HasSum (fun j => ev (f j)) (ev (NormedSpace.exp M)) :=
    he.map ev ev.continuous_of_finiteDimensional
  have hz : ∀ j ≠ P, ev (f j) = 0 := by
    intro j hj
    change ((j.factorial:ℂ)⁻¹ • M^j) x y = 0
    rw [Matrix.smul_apply,hM.pow _ x y (by omega),smul_zero]
  have he' := hh.unique (hasSum_single P hz)
  refine he'.trans ?_
  change ((P.factorial:ℂ)⁻¹ • M^P) x y = _
  rw [Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem exponential_odd (hM : Raises 2 M) (x y : States K m)
    (h : ∀ j : ℕ, level x + 2*j ≠ level y) : NormedSpace.exp M x y = 0 := by
  let ev : Matrix (States K m) (States K m) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => Z x y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map ev ev.continuous_of_finiteDimensional
  exact he.unique (hasSum_zero.congr_fun fun i => by
    change ((i.factorial:ℂ)⁻¹ • M^i) x y = 0
    rw [Matrix.smul_apply,hM.pow i x y (h i),smul_zero])

end Raises

theorem noise_raises (i : Fin m) (z b : Bool) (a : Fin 3) :
    Raises 1 (TraceTensor.single i (replicaNoise K z b a)) := by
  apply Raises.single
  intro x y h
  cases b <;> simp [replicaNoise,noise,h]

theorem drift_raises (p : Model) (i : Fin m) (z b : Bool) :
    Raises 2 (TraceTensor.single i (drift K z p b)) := by
  apply Raises.single
  intro x y h
  simp [drift,h]

theorem generator_raises (p : Model) (K : ℕ) (s : Slots) (b : Bool) :
    Raises 2 (generator p K s b) := by
  unfold generator TraceReplica.gen
  refine Raises.add (Raises.sum fun i _ => drift_raises p i _ b)
    (Raises.sum fun i _ => Raises.sum fun j _ => Raises.sum fun a _ => ?_)
  exact (noise_raises i _ b a).mul (noise_raises j _ b a)

theorem initial_level (K : ℕ) (s : Slots) (x : Fin s.length → Fin 2) :
    level (initial K (s := s) x) = 0 := by simp [initial,level]

theorem end_level (K : ℕ) (s : Slots) (x : Fin s.length → Fin 2)
    (hs : ∀ a ∈ s, requested a ≤ K) :
    level (finalIndex K s x) = (s.map requested).sum := by
  unfold level
  have he (i : Fin s.length) : (finalIndex K s x i).1.val = requested (s.get i) :=
    min_eq_left (hs _ (List.get_mem _ _))
  simp_rw [he]
  rw [← Fin.sum_ofFn]
  change (List.ofFn (requested ∘ s.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem end_level_slots (hK : 1 ≤ K) (s : List ℕ) (u : ℕ)
    (x : Fin (slots s u).length → Fin 2) (hs : ∀ k ∈ s, k ≤ K) :
    level (finalIndex K (slots s u) x) = u+s.sum := by
  rw [end_level]
  · simp [slots,requested,Function.comp_def,List.map_map]
  intro a ha
  rw [slots,List.mem_append] at ha
  rcases ha with h|h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact hK
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact hs k hk

end Hubbard.RingSeries

module

public import Hubbard.EdgeHamiltonian
import Mathlib.Algebra.BigOperators.Fin

/-!
# Closed paths and weighted sign cancellation

A trace with an arbitrary final matrix is a sum over all finite
trajectories, including the zero-step case. A diagonal insertion imposes
the time boundary condition. Enlarging the set of bonds can only increase
the endpoint numerator at each order of the shifted expansion.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem path_trace (A B : Matrix ι ι ℂ) (n : ℕ) :
    (A^n * B).trace =
      ∑ f : Fin (n+1) → ι, (∏ i : Fin n, A (f i.castSucc) (f i.succ)) *
        B (f (Fin.last n)) (f 0) := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero, one_mul, Matrix.trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => ι))]
    simp [Fin.consEquiv, Fintype.sum_prod_type]
  | succ n ih =>
    rw [pow_succ', mul_assoc, Matrix.trace_mul_comm, mul_assoc, ih,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => ι)),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
    ring

variable {L n : ℕ}

def clockEdge (t u : Fin (n+1)) : Prop :=
  (∃ i : Fin n, t = i.castSucc ∧ u = i.succ) ∨ (t = Fin.last n ∧ u = 0)

abbrev Path (L n : ℕ) := Fin (n+1) → Conf L

def reflectPath (f : Path L n) := turn clockEdge 0 f

theorem reflectPath_twice (f : Path L n) : reflectPath (reflectPath f) = f :=
  turn_involutive clockEdge 0 f

def pathWeight (U μ : ℝ) (B : Bonds L) (f : Path L n) : ℝ :=
  if f (Fin.last n) = f 0 then ∏ i : Fin n, step U μ B (f i.castSucc) (f i.succ) else 0

variable (U μ : ℝ) (B : Bonds L) (f : Path L n)

theorem pathWeight_reflect : pathWeight U μ B (reflectPath f) = pathWeight U μ B f := by
  unfold pathWeight reflectPath
  simp only [eq_turn clockEdge 0 f (t := Fin.last n) (u := 0) (.inr ⟨rfl,rfl⟩)]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    step_turn U μ B clockEdge 0 f (.inl ⟨i,rfl,rfl⟩)

theorem pathWeight_nonneg : 0 ≤ pathWeight U μ B f := by
  unfold pathWeight
  split
  · exact Finset.prod_nonneg fun i _ => step_nonneg _ _ _ _ _
  · exact le_rfl

theorem pathWeight_mono {A : Bonds L} (hab : A ⊆ B) :
    pathWeight U μ A f ≤ pathWeight U μ B f := by
  unfold pathWeight
  split
  · exact Finset.prod_le_prod₀ (fun _ _ => step_nonneg _ _ _ _ _)
      (fun _ _ => step_mono _ _ _ _ _ hab)
  · exact le_rfl

theorem height_small (s : Conf L) (i : ℕ) : |height s i - height s (i+1)| ≤ 1 := by
  rw [abs_sub_comm, height]
  by_cases hi : i < L
  · let j : Fin L := ⟨i,hi⟩
    change |pref (diff s) (j.val+1) - pref (diff s) j.val| ≤ 1
    rw [pref_succ, add_sub_cancel_left]
    exact abs_diff_le s j
  · rw [pref_large _ (show L ≤ i from by omega), pref_large _ (show L ≤ i+1 from by omega)]
    simp

theorem path_small (hp : pathWeight U μ B f ≠ 0) (x y : Fin (n+1) × ℕ)
    (h : graph clockEdge x y) : |surface f x - surface f y| ≤ 1 := by
  obtain ⟨t,i⟩ := x
  obtain ⟨u,j⟩ := y
  simp only [graph, clockEdge, surface] at h ⊢
  unfold pathWeight at hp
  split at hp
  · rename_i hc
    rcases h with ⟨rfl,rfl⟩ | ⟨(⟨k,rfl,rfl⟩ | ⟨rfl,rfl⟩),rfl⟩
    · exact height_small _ _
    · exact step_small U μ B _ _ (Finset.prod_ne_zero_iff.mp hp k (Finset.mem_univ _)) _
    · simp [hc]
  · contradiction

def endpoint (s : Conf L) : ℝ :=
  (height s L : ℝ) * height s 1

theorem path_sign (hp : pathWeight U μ B f ≠ 0) :
    0 ≤ endpoint (f 0) + endpoint (reflectPath f 0) := by
  have he := pair_nonneg (graph clockEdge) (0,L) (surface f)
    (path_small U μ B f hp) (0,1)
  simp only [endpoint, reflectPath, height_turn, turned]
  exact_mod_cast he

theorem path_sum_mono {A : Bonds L} (hab : A ⊆ B) (n : ℕ) :
    (∑ f : Path L n, pathWeight U μ A f * endpoint (f 0)) ≤
      ∑ f : Path L n, pathWeight U μ B f * endpoint (f 0) := by
  let E : Path L n ≃ Path L n :=
    ⟨reflectPath, reflectPath, reflectPath_twice, reflectPath_twice⟩
  let w (f : Path L n) := (pathWeight U μ B f - pathWeight U μ A f) * endpoint (f 0)
  have he : 0 ≤ ∑ f : Path L n, (w f + w (E f)) := by
    refine Finset.sum_nonneg fun f _ => ?_
    have hm := pathWeight_mono U μ B f hab
    change 0 ≤ w f + w (reflectPath f)
    simp only [w, pathWeight_reflect, ← mul_add]
    by_cases hp : pathWeight U μ B f = 0
    · have hz := le_antisymm (hm.trans_eq hp) (pathWeight_nonneg U μ A f)
      simp [hp,hz]
    · exact mul_nonneg (sub_nonneg.mpr hm) (path_sign U μ B f hp)
  rw [Finset.sum_add_distrib, E.sum_comp w] at he
  have hw : 0 ≤ ∑ f, w f := by linarith
  simp only [w, sub_mul, Finset.sum_sub_distrib, sub_nonneg] at hw
  exact hw

end Hubbard.Edge


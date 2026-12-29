module

public import Hubbard.LineCumulantLow
public import Hubbard.LineMomentumBound
public import Hubbard.LineModes

/-!
# Separated words on the infinite chain

A block is a centred even observable. Its support can be an interval
containing several internal centres. The operator norm bound is uniform.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

structure Block (p : Model) (w : ℕ) (M : ℝ) where
  c : ℤ
  op : ChainAlg
  local_even : op ∈ evenAlg annihilate (around c w)
  centred : state p op = 0
  bound : ‖op‖ ≤ M

variable {p : Model} {w n l : ℕ} {M : ℝ}
  {X Y : Fin l → Block p w M}

def Block.shift (x : Block p w M) (z : ℤ) : Block p w M where
  c := x.c + z
  op := translate z x.op
  local_even := translate_even_around z x.local_even
  centred := by rw [state_translate,x.centred]
  bound := by rw [norm_translate]; exact x.bound

def Spaced (n : ℕ) (X : Fin l → Block p w M) : Prop :=
  ∀ i j, i < j → (X i).c + 4*w + 2*n ≤ (X j).c

def word (X : Fin l → Block p w M) : ChainAlg :=
  (List.ofFn (fun i => (X i).op)).prod

theorem word_empty (X : Fin 0 → Block p w M) : word X = 1 := by simp [word]

theorem word_succ (X : Fin (l+1) → Block p w M) :
    word X = (X 0).op * word (fun i : Fin l => X i.succ) := by
  simp only [word,List.ofFn_succ,List.prod_cons]

theorem Spaced.tail {X : Fin (l+1) → Block p w M} (h : Spaced n X) :
    Spaced n (fun i : Fin l => X i.succ) :=
  fun i j hlt => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hlt)

theorem Spaced.shift (h : Spaced n X) (z : ℤ) :
    Spaced n (fun i => (X i).shift z) := by
  intro i j hij
  have := h i j hij
  simp only [Block.shift]
  omega

theorem word_shift (X : Fin l → Block p w M) (z : ℤ) :
    word (fun i => (X i).shift z) = translate z (word X) := by
  induction l with
  | zero => rw [word_empty,word_empty,map_one]
  | succ l ih => rw [word_succ,word_succ X,map_mul,ih]; rfl

theorem norm_word (X : Fin l → Block p w M) : ‖word X‖ ≤ M^l := by
  induction l with
  | zero => rw [word_empty, norm_one_line, pow_zero]
  | succ l ih =>
    rw [word_succ, pow_succ']
    exact norm_mul_le_of_le (X 0).bound (ih _)

theorem word_mem {S : Set ℤ} (h : ∀ i, around (X i).c w ⊆ S) :
    word X ∈ alg annihilate S := by
  induction l with
  | zero => rw [word_empty]; exact one_mem _
  | succ l ih =>
    rw [word_succ]
    exact mul_mem (alg_mono (h 0) (evenAlg_le (X 0).local_even))
      (ih fun i => h i.succ)

theorem Spaced.tail_mem {X : Fin (l+1) → Block p w M} (h : Spaced n X) :
    word (fun i : Fin l => X i.succ) ∈
      alg annihilate (Set.Ioi ((X 0).c + 3*w + 2*n - 1)) := by
  refine word_mem fun i a ha => ?_
  have := h 0 i.succ (Fin.succ_pos _)
  simp only [around,Set.mem_Icc,Set.mem_Ioi] at ha ⊢
  omega

theorem word_box {D : ℕ} (h : ∀ i, (X i).c.natAbs + w ≤ D) :
    word X ∈ alg annihilate (box D : Set ℤ) := by
  refine word_mem fun i a ha => ?_
  have := h i
  simp only [around,Set.mem_Icc,Finset.mem_coe,mem_box] at ha ⊢
  omega

theorem summable_word {D : ℕ} (hx : ∀ i, (X i).c.natAbs + w ≤ D)
    (hy : ∀ i, (Y i).c.natAbs + w ≤ D) : Summable (pairAt p (word X) (word Y)) := by
  have h : (box D : Set ℤ) ⊆ Set.Icc (-(D:ℤ)) D := by
    intro i hi
    simp only [Finset.mem_coe,mem_box,Set.mem_Icc] at hi ⊢
    omega
  exact summable_chainCov_Icc p (alg_mono h (word_box hx)) (alg_mono h (word_box hy))

end Hubbard.Line.Many
module

public import Hubbard.LineManyDirectional

/-!
# Removing ordinary sites from both ends of a consecutive special group

Each ordinary site carries a direction. In that direction it is separated
from the entire remaining word, including the exceptional observable A.
No restriction is imposed on distances between the coordinates of A.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace Direction

variable {p : Model} {n m : ℕ} {M : ℝ} {d : Fin m → Bool}
  {X Y : Fin m → Block p 1 M} {A B : ChainAlg}

def remaining (n : ℕ) (d : Bool) (x : ℤ) := rear d (Direction.pos d x + 3 + 2*n - 1)

structure Outer (n : ℕ) (d : Fin m → Bool) (X : Fin m → Block p 1 M) (A : ChainAlg) : Prop where
  bound : ‖A‖ ≤ M
  mean : state p A = 0
  later : ∀ i j, i < j → (X j).op ∈ alg annihilate (remaining n (d i) (X i).c)
  last : ∀ i, A ∈ alg annihilate (remaining n (d i) (X i).c)

theorem translate_remaining {dir : Bool} {x : ℤ}
    (h : A ∈ alg annihilate (remaining n dir x)) (z : ℤ) :
    translate z A ∈ alg annihilate (remaining n dir (x+z)) := by
  refine translate_mem_alg z h fun i hi => ?_
  simp only [remaining,rear,Set.mem_ofPred_eq,Direction.pos_add] at hi ⊢
  omega

theorem Outer.shift (hx : Outer n d X A) (z : ℤ) :
    Outer n d (fun i => (X i).shift z) (translate z A) :=
  ⟨by rw [norm_translate]; exact hx.bound, by rw [state_translate,hx.mean],
    fun i j h => translate_remaining (hx.later i j h) z,
    fun i => translate_remaining (hx.last i) z⟩

theorem Outer.norm (hx : Outer n d X A) : ‖word X * A‖ ≤ M^(m+1) := by
  rw [pow_succ]
  exact norm_mul_le_of_le (norm_word X) hx.bound

theorem word_mem_of_mem {S : Set ℤ} (h : ∀ i, (X i).op ∈ alg annihilate S) :
    word X ∈ alg annihilate S := by
  induction m with
  | zero => rw [word_empty]; exact one_mem _
  | succ m ih =>
    rw [word_succ]
    exact mul_mem (h 0) (ih fun i => h i.succ)

theorem Outer.tail {d : Fin (m+1) → Bool} {X : Fin (m+1) → Block p 1 M}
    (h : Outer n d X A) : Outer n (fun i : Fin m => d i.succ) (fun i => X i.succ) A :=
  ⟨h.bound,h.mean,fun i j hij => h.later i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
    fun i => h.last i.succ⟩

theorem Outer.tail_mem {d : Fin (m+1) → Bool} {X : Fin (m+1) → Block p 1 M}
    (h : Outer n d X A) : word (fun i : Fin m => X i.succ) * A ∈
      alg annihilate (remaining n (d 0) (X 0).c) :=
  mul_mem (word_mem_of_mem (fun i => h.later 0 i.succ (Fin.succ_pos _))) (h.last 0)

theorem outer_match (hM : 1 ≤ M) (hn : 0 < n) (hx : Outer n d X A) (hy : Outer n d Y B) :
    ‖state p (star (word X * A) * (word Y * B))‖ ≤
      (∏ i, ‖state p (star (X i).op * (Y i).op)‖) * ‖state p (star A * B)‖ +
        (m:ℝ)*2*M^(2*(m+1))*rate p^n := by
  have h₀ := zero_le_one.trans hM
  have hp := rate_pos p
  induction m with
  | zero => simp [word_empty]
  | succ m ih =>
    rw [word_succ X, word_succ Y, mul_assoc (X 0).op, mul_assoc (Y 0).op,
      Fin.prod_univ_succ, mul_assoc ‖state p _‖]
    have hs := Direction.peel (d := d 0) (x := X 0) (y := Y 0) hn hx.tail_mem hy.tail_mem
      hx.tail.norm hy.tail.norm
    have he : ‖state p (star (X 0).op * (Y 0).op)‖ ≤ M*M :=
      (norm_state_apply_le p _).trans
        (norm_mul_le_of_le (by rw [norm_star]; exact (X 0).bound) (Y 0).bound)
    refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih hx.tail hy.tail)
      (norm_nonneg _)) le_rfl).trans ?_)
    rw [mul_add,add_assoc]
    refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (m:ℝ)*2*M^(2*(m+1))*rate p^n)) le_rfl).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

theorem outer_mean (hn : 0 < n) (hx : Outer n d X A) :
    ‖state p (word X * A)‖ ≤ rate p ^ n * (2 * M^(m+1)) := by
  have hp := rate_pos p
  have hM := (norm_nonneg _).trans hx.bound
  cases m with
  | zero => rw [word_empty,one_mul,hx.mean,norm_zero]; positivity
  | succ m =>
    have h := Direction.cluster p (k := Direction.pos (d 0) (X 0).c + 1) (n := n)
      (evenAlg_le (Direction.left_mem (d := d 0) (X 0) (by simp)))
      (alg_mono (rear_mono (by omega)) hx.tail_mem)
    rw [chainCov, (X 0).centred, zero_mul, sub_zero] at h
    rw [word_succ,mul_assoc,pow_succ' M (m+1), ← mul_assoc 2]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (X 0).bound (by norm_num)) hx.tail.norm
      (norm_nonneg _) (by positivity)) (by positivity))

theorem outer_cov (hM : 1 ≤ M) (hn : 0 < n) (hx : Outer n d X A) (hy : Outer n d Y B) :
    ‖chainCov p (star (word X * A)) (word Y * B)‖ ≤
      (∏ i, ‖state p (star (X i).op * (Y i).op)‖) * ‖state p (star A * B)‖ +
        ((m+1:ℕ)+2:ℝ)*2*M^(2*(m+1))*rate p^n := by
  rw [chainCov]
  have hm : ‖state p (star (word X * A)) * state p (word Y * B)‖ ≤
      (rate p ^ n * (2 * M^(m+1))) * M^(m+1) := by
    rw [norm_mul, state_star,norm_star]
    exact mul_le_mul (outer_mean hn hx) ((norm_state_apply_le p _).trans hy.norm)
      (norm_nonneg _) (mul_nonneg (pow_nonneg (rate_pos p).le _) (by have := zero_le_one.trans hM; positivity))
  refine (norm_sub_le _ _).trans ((add_le_add (outer_match hM hn hx hy) hm).trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hp := rate_pos p
  have h₀ := zero_le_one.trans hM
  rw [mul_comm 2 (m+1),pow_mul,Nat.cast_succ]
  nlinarith only [show 0 ≤ (M^(m+1))^2 * rate p^n by positivity]

end Hubbard.Line.Many
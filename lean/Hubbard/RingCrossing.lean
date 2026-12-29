module

public import Hubbard.RingObservationBound
public import Hubbard.RingMonomial

/-!
# Averaging a trace with a tile across the cut

The cut may also occur in other trace factors. Its position enters the
admissible sets of their words as a parameter. Averaging over translations
then gives one ordinary position sum for the crossing tile.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked Fock Finset

variable (p : Model) {n k D d w : ℕ} [NeZero n] {c : ℝ}

theorem close_entry (hh : p.h = 0) (hn : 6 ≤ n)
    {F : Unit × Fin (2*n) → Chain.Space (2*n)}
    (hf : Expansion p (bound p) false D c F)
    (z : Fin (2*n)) (hw : w ∈ Icc 2 3) (hd : d ∈ Icc 2 (min k 3)) (i j : Fin 2) :
    Expansion p (bound p) false (k+D) (200^k * c) (fun b : Unit =>
      ∑ a : Fin (2*n), (scale n k •
        (tile annihilator p.U (z+a) 0 w d i j *
          tiled annihilator p.U (z+a) w (2*n) (k-d) j i)) * F (b,a)) := by
  rw [mem_Icc] at hw hd
  have ht := tiled_expansion p hh hn (k-d) (ι := Unit × Fin (2*n))
    (fun b => z+b.2) (fun _ => w) j i
  have hx := entry_letter p hh hn (m := false) (k := k) (w := w) (d := d)
    (mem_filter.mpr ⟨mem_orders.mpr (by omega),by simp⟩) (mem_range.mpr (by omega)) i j
  have hp := (ht.mul hf).front hx (fun _ => z - (n:Fin (2*n))) (fun _ _ => 1) (by simp)
  refine (hp.mono (by omega : d+(k-d+D) ≤ k+D)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k d)) hf.nonneg)).congr ?_
  intro b
  rw [Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [entry_shift,one_smul,← mul_assoc,mul_smul_comm,← smul_mul_assoc,
    smul_smul,← scale_add,Nat.add_sub_of_le (by omega : d ≤ k)]
  rfl

theorem close_crossing (hh : p.h = 0) (hn : 6 ≤ n)
    {F : Unit × Fin (2*n) → Chain.Space (2*n)}
    (hf : Expansion p (bound p) false D c F) (k : ℕ) :
    Expansion p (bound p) false (k+D) (32 * (200^k * c)) (fun b : Unit =>
      ∑ a : Fin (2*n), (scale n k •
        (∑ w ∈ Icc (2:ℕ) 3, ∑ h ∈ Ico (1:ℕ) w, ∑ d ∈ Icc 2 (min k 3),
          Matrix.trace (tile annihilator p.U (-(h:Fin (2*n))+a) 0 w d *
            tiled annihilator p.U (-(h:Fin (2*n))+a) w (2*n) (k-d)))) * F (b,a)) := by
  have hm := hf.nonneg
  let G := fun (w h d : ℕ) (i j : Fin 2) (b : Unit) (a : Fin (2*n)) =>
    (scale n k • (tile annihilator p.U (-(h:Fin (2*n))+a) 0 w d i j *
      tiled annihilator p.U (-(h:Fin (2*n))+a) w (2*n) (k-d) j i)) * F (b,a)
  let C := (200:ℝ)^k * c
  have hc : 0 ≤ C := by unfold C; positivity
  have h₁ (w : ℕ) (hw : w ∈ Icc 2 3) (h : ℕ) (d : ℕ) (hd : d ∈ Icc 2 (min k 3)) :
      Expansion p (bound p) false (k+D) (4*C)
        (fun b => ∑ i, ∑ j, ∑ a, G w h d i j b a) := by
    have h₂ := Expansion.sum univ _ (fun i _ => Expansion.sum univ _
      (fun j _ => close_entry p hh hn hf (-(h:Fin (2*n))) hw hd i j))
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat,← mul_assoc,
      show (2:ℝ)*2=4 by norm_num,G,C] using h₂
  have h₂ (w : ℕ) (hw : w ∈ Icc 2 3) (h : ℕ) :
      Expansion p (bound p) false (k+D) (8*C)
        (fun b => ∑ d ∈ Icc 2 (min k 3), ∑ i, ∑ j, ∑ a, G w h d i j b a) := by
    refine (Expansion.sum _ _ (h₁ w hw h)).mono le_rfl ?_
    have he : ((Icc 2 (min k 3)).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (Icc 2 (min k 3)).card ≤ 2 by rw [Nat.card_Icc]; omega)
    nlinarith
  have h₃ (w : ℕ) (hw : w ∈ Icc 2 3) :
      Expansion p (bound p) false (k+D) (16*C) (fun b =>
        ∑ h ∈ Ico 1 w, ∑ d ∈ Icc 2 (min k 3), ∑ i, ∑ j, ∑ a, G w h d i j b a) := by
    refine (Expansion.sum _ _ (fun h _ => h₂ w hw h)).mono le_rfl ?_
    have he : ((Ico 1 w).card : ℝ) ≤ 2 := by
      rw [mem_Icc] at hw
      exact_mod_cast (show (Ico 1 w).card ≤ 2 by rw [Nat.card_Ico]; omega)
    nlinarith
  refine ((Expansion.sum _ _ h₃).mono le_rfl ?_).congr ?_
  · change _ ≤ 32*C
    rw [Nat.card_Icc]
    norm_num
    linarith
  · intro b
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.smul_sum,Finset.sum_mul]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm

end Hubbard.RingSeries

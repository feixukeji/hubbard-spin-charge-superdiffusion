module

public import Hubbard.ManyColonControl

/-!
# Fully symmetrized colon products with one to three centred factors

The ordered subtraction is averaged over all permutations. Each internal
pair therefore appears once with its Jordan expectation. No separation
assumption is made inside the group.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace
variable {p : Model} {w m : ℕ} {M : ℝ}

def colon₂ (a b : Block p w M) :=
  (1/2 : ℂ) • (raw₂ p a.op b.op + raw₂ p b.op a.op)

def colon₃ (a b c : Block p w M) :=
  (1/6 : ℂ) • (raw₃ p a.op b.op c.op + raw₃ p a.op c.op b.op +
    raw₃ p b.op a.op c.op + raw₃ p b.op c.op a.op +
    raw₃ p c.op a.op b.op + raw₃ p c.op b.op a.op)

def colon : {m : ℕ} → (Fin m → Block p w M) → ChainAlg
  | 1, X => (X 0).op
  | 2, X => colon₂ (X 0) (X 1)
  | 3, X => colon₃ (X 0) (X 1) (X 2)
  | _, _ => 0

@[simp] theorem colon_one (X : Fin 1 → Block p w M) : colon X = (X 0).op := rfl
@[simp] theorem colon_two (X : Fin 2 → Block p w M) : colon X = colon₂ (X 0) (X 1) := rfl
@[simp] theorem colon_three (X : Fin 3 → Block p w M) :
    colon X = colon₃ (X 0) (X 1) (X 2) := rfl

theorem controlled_colon (X : Fin m → Block p w M) :
    Controlled (fun i => (X i).c) w (colon X) (5*M^m) := by
  have h := Controlled.atom X
  have zero (hM : 0 ≤ 5*M^m) : Controlled (fun i => (X i).c) w 0 (5*M^m) := by
    have h' : Controlled (fun i => (X i).c) w 0 0 := by
      simpa only [zero_smul,norm_zero,zero_mul] using
        (Controlled.one (x := fun i => (X i).c) (w := w)).smul 0
    exact h'.mono hM
  match m with
  | 0 => exact zero (by norm_num)
  | 1 =>
    have hm := (norm_nonneg _).trans (X 0).bound
    exact (h 0).mono (by rw [pow_one]; linarith)
  | 2 =>
    have hc := ((Controlled.raw₂ p (h 0) (h 1)).add
      (Controlled.raw₂ p (h 1) (h 0))).smul (1/2)
    refine hc.mono ?_
    rw [norm_div,norm_one,Complex.norm_ofNat]
    nlinarith [sq_nonneg M]
  | 3 =>
    have hc (i j k : Fin 3) := Controlled.raw₃ p (h i) (h j) (h k)
    refine ((((((hc 0 1 2).add (hc 0 2 1)).add (hc 1 0 2)).add (hc 1 2 0)).add
      (hc 2 0 1)).add (hc 2 1 0) |>.smul (1/6)).mono ?_
    rw [norm_div,norm_one,Complex.norm_ofNat]
    exact le_of_eq (by ring)
  | _+4 =>
    have hm := (norm_nonneg _).trans (X 0).bound
    exact zero (by positivity)

theorem norm_colon (X : Fin m → Block p w M) : ‖colon X‖ ≤ 5*M^m :=
  (controlled_colon X).norm

theorem colon_even (X : Fin m → Block p w M) {S : Set ℤ}
    (h : ∀ i, around (X i).c w ⊆ S) : colon X ∈ evenAlg annihilate S :=
  (controlled_colon X).local_even h

theorem colon_centred (X : Fin m → Block p w M) : state p (colon X) = 0 := by
  match m with
  | 0 => exact map_zero _
  | 1 => exact (X 0).centred
  | 2 => simp only [colon_two,colon₂,map_smul,map_add,raw₂_centred,add_zero,smul_zero]
  | 3 =>
    have hc (i j k : Fin 3) := raw₃_centred p (X i).centred (X j).centred (X k).centred
    simp only [colon_three,colon₃,map_smul,map_add,hc,add_zero,smul_zero]
  | _+4 => exact map_zero _

theorem colon_shift (X : Fin m → Block p w M) (z : ℤ) :
    colon (fun i => (X i).shift z) = translate z (colon X) := by
  match m with
  | 0 => exact (map_zero _).symm
  | 1 => rfl
  | 2 => simp only [colon_two,colon₂,Block.shift,translate_raw₂,map_add,map_smul]
  | 3 => simp only [colon_three,colon₃,Block.shift,translate_raw₃,map_add,map_smul]
  | _+4 => exact (map_zero _).symm

end Hubbard.Line.Many

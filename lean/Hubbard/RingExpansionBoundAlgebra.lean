module

public import Hubbard.RingExpansion

/-!
# Products and adjoints of ring expansions

Concatenation keeps the two sets of positions independent. Taking the
adjoint reverses the order of the letters and their positions together.
Both operations retain the normalization at the actual sum of degrees.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMarked

section Words
variable {L k l : ℕ} [NeZero L]

private def joinWeight (w : (Fin k → Fin L) → ℂ) (v : (Fin l → Fin L) → ℂ)
    (f : Fin (k+l) → Fin L) : ℂ :=
  w (fun i => f (Fin.castAdd l i)) * v (fun i => f (Fin.natAdd k i))

private theorem word_append (A : Fin k → Chain.Space L) (D : Fin l → Chain.Space L)
    (f : Fin k → Fin L) (g : Fin l → Fin L) :
    word (Fin.append A D) (Fin.append f g) = word A f * word D g := by
  unfold word
  rw [List.ofFn_add, List.prod_append]
  simp only [Fin.append_left', Fin.append_right]

private theorem weighted_mul (A : Fin k → Chain.Space L) (D : Fin l → Chain.Space L)
    (w : (Fin k → Fin L) → ℂ) (v : (Fin l → Fin L) → ℂ) :
    weighted A w * weighted D v = weighted (Fin.append A D) (joinWeight w v) := by
  have he := Equiv.sum_comp (Fin.appendEquiv k l)
    (fun f => joinWeight w v f • word (Fin.append A D) f)
  rw [Fintype.sum_prod_type] at he
  unfold weighted
  rw [← he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (w f • word A f) * (v g • word D g) =
    joinWeight w v (Fin.append f g) • word (Fin.append A D) (Fin.append f g)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, word_append]
  simp only [joinWeight, Fin.append_left, Fin.append_right]

private theorem star_weighted (A : Fin k → Chain.Space L) (w : (Fin k → Fin L) → ℂ) :
    star (weighted A w) =
      weighted (fun i => star (A i.rev)) (fun f => star (w fun i => f i.rev)) := by
  let e : (Fin k → Fin L) ≃ (Fin k → Fin L) :=
    ⟨fun f i => f i.rev, fun f i => f i.rev, by intro f; simp, by intro f; simp⟩
  unfold weighted
  rw [star_sum, ← Equiv.sum_comp e (fun f => star (w f • word A f))]
  refine Finset.sum_congr rfl fun f _ => ?_
  change star (w (fun i => f i.rev) • word A (fun i => f i.rev)) = _
  simp only [star_smul, word, star_prod, Fin.rev_rev, map_star]

private theorem sum_append (q : Fin k → ℕ) (s : Fin l → ℕ) :
    (∑ i, Fin.append q s i) = (∑ i, q i) + ∑ i, s i := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem scale_append (n : ℕ) (q : Fin k → ℕ) (s : Fin l → ℕ) :
    scale n (∑ i, Fin.append q s i) = scale n (∑ i, q i) * scale n (∑ i, s i) := by
  rw [sum_append, scale, scale, scale, pow_add]

end Words

variable {n : ℕ} [NeZero n] {p : Model} {B : ℝ} {ι : Type} {m m' : Bool}
  {d d' : ℕ} {c c' : ℝ} {F G : ι → Chain.Space (2*n)}

theorem Expansion.nonneg (h : Expansion p B m d c F) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | add _ _ ih ig => exact add_nonneg ih ig
  | mono _ _ he ih => exact ih.trans he
  | atom => exact zero_le_one

private theorem atom_product {k l : ℕ}
    (A : Fin k → Chain.Space (2*n)) (q : Fin k → ℕ) (t : Fin k → Bool)
    (w : ι → (Fin k → Fin (2*n)) → ℂ)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hd : ∑ i, q i ≤ d)
    (hm : m = true → ∃ i, t i = true) (hw : ∀ b f, ‖w b f‖ ≤ 1)
    (D : Fin l → Chain.Space (2*n)) (s : Fin l → ℕ) (u : Fin l → Bool)
    (v : ι → (Fin l → Fin (2*n)) → ℂ)
    (hD : ∀ i, Letter p B (u i) (s i) (D i)) (hd' : ∑ i, s i ≤ d')
    (hm' : m' = true → ∃ i, u i = true) (hv : ∀ b f, ‖v b f‖ ≤ 1) :
    Expansion p B (m || m') (d+d') 1 (fun b =>
      (scale n (∑ i, q i) • weighted A (w b)) * (scale n (∑ i, s i) • weighted D (v b))) := by
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, weighted_mul, ← scale_append]
  refine Expansion.atom (Fin.append A D) (Fin.append q s) (Fin.append t u)
    (fun b => joinWeight (w b) (v b)) ?_ ?_ ?_ ?_
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using ha i
    | right i => simpa only [Fin.append_right] using hD i
  · rw [sum_append]
    exact Nat.add_le_add hd hd'
  · intro h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi⟩ := hm h
      exact ⟨Fin.castAdd l i, (Fin.append_left t u i).trans hi⟩
    · obtain ⟨i, hi⟩ := hm' h
      exact ⟨Fin.natAdd k i, (Fin.append_right t u i).trans hi⟩
  · intro b f
    rw [joinWeight, norm_mul]
    exact (mul_le_mul (hw b _) (hv b _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Ordered multiplication joins the degrees and retains a mark from either factor. -/
theorem Expansion.mul (h : Expansion p B m d c F) (g : Expansion p B m' d' c' G) :
    Expansion p B (m || m') (d+d') (c*c') (fun b => F b * G b) := by
  induction h with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih ig =>
    simp only [add_mul]
    exact ih.add ig
  | mono _ hd hc ih =>
    exact ih.mono (Nat.add_le_add_right hd _) (mul_le_mul_of_nonneg_right hc g.nonneg)
  | atom A q t w ha hd hm hw =>
    rw [one_mul]
    induction g with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih ig =>
      simp only [mul_add]
      exact ih.add ig
    | mono _ hd' hc' ih => exact ih.mono (Nat.add_le_add_left hd' _) hc'
    | atom D s u v hD hd' hm' hv =>
      exact atom_product A q t w ha hd hm hw D s u v hD hd' hm' hv

private theorem star_letter {A : Chain.Space (2*n)} (h : Letter p B m d A) :
    Letter p B m d (star A) := by
  obtain ⟨ha, hb, hd, hm, hz, hr⟩ := h
  refine ⟨star_mem ha, by rwa [norm_star], hd, hm, fun hi => by rw [expect_star, hz hi, star_zero], ?_⟩
  intro hi
  obtain ⟨x,hx⟩ := hr hi
  exact ⟨x,hx.star⟩

/-- Adjointing reverses the entire ordered word, including its degree and mark labels. -/
theorem Expansion.star (h : Expansion p B m d c F) :
    Expansion p B m d c (fun b => star (F b)) := by
  induction h with
  | zero => simp only [star_zero]; exact .zero
  | add _ _ ih ig =>
    simp only [star_add]
    exact ih.add ig
  | mono _ hd hc ih => exact ih.mono hd hc
  | @atom d k A q t w ha hd hm hw =>
    have he : (∑ i : Fin k, q i.rev) = ∑ i, q i := Equiv.sum_comp Fin.revPerm q
    have hs (d : ℕ) : Star.star (scale n d) = scale n d := by simp [scale]
    simp only [star_smul, hs, star_weighted, ← he]
    refine Expansion.atom (fun i => Star.star (A i.rev)) (fun i => q i.rev) (fun i => t i.rev)
      (fun b f => Star.star (w b fun i => f i.rev)) (fun i => star_letter (ha i.rev))
      (he.trans_le hd) ?_ ?_
    · intro h
      obtain ⟨i, hi⟩ := hm h
      exact ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩
    · intro b f
      rw [norm_star]
      exact hw b _

end Hubbard.Line.RingMarked

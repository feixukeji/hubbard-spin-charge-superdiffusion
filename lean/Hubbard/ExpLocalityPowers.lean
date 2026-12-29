module

public import Hubbard.ExpLocalitySeries
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# One-dimensional propagation of a local insertion

Each application of the generator splits into an interior part supported in
the original interval and a boundary part extending its radius by one. There
are at most two new bonds, independent of the radius. Tracking these two
parts separately, instead of applying a uniform bound to the extensive
Hamiltonian, gives estimates at every finite complex time.
-/

@[expose] public section
noncomputable section

namespace Hubbard.ExpLocality

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Outside the one-step neighbourhood of the interval of radius `m` centred
at `c`, all interaction terms commute with `X`. -/
def Near (h : ℤ → A) (c : ℤ) (m : ℕ) (X : A) : Prop :=
  ∀ i, (m : ℤ) + 1 < |i - c| → Commute (h i) X

variable {h : ℤ → A} {c : ℤ} {b d X : A} {K : ℝ} {m : ℕ}

omit [NormedAlgebra ℝ A] in
theorem Near.mono {l : ℕ} (hx : Near h c m X) (hml : m ≤ l) : Near h c l X := by
  intro i hi
  exact hx i (by omega)

omit [NormedAlgebra ℝ A] in
private theorem near_sum {T : Finset ℤ} (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hs : ∀ i ∈ T, |i - c| ≤ (m : ℤ)) : Near h c m (∑ i ∈ T, h i) := by
  intro i hi
  refine Commute.sum_right _ _ _ ?_
  intro j hj
  apply hc
  have hdist := abs_sub_le i j c
  have hj' := hs j hj
  omega

private theorem near_gen {H : A} (hH : Near h c m H) (hb : Near h c m b)
    (hd : Near h c m d) (hx : Near h c m X) : Near h c m (generator H b d X) := by
  intro i hi
  rw [generator_apply]
  exact (((hH i hi).add_right (hb i hi)).mul_right (hx i hi)).sub_right
    ((hx i hi).mul_right ((hH i hi).add_right (hd i hi)))

private theorem generator_truncate (S : Finset ℤ) (b d : A) (hx : Near h c m X) :
    generator (∑ i ∈ S, h i) b d X =
      generator (∑ i ∈ S with |i-c| ≤ (m : ℤ)+1, h i) b d X := by
  let p (i : ℤ) := |i-c| ≤ (m : ℤ)+1
  have he : Commute (∑ i ∈ S with ¬ p i, h i) X := by
    apply Commute.sum_left
    intro i hi
    exact hx i (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have cancel (M N : A) (hN : Commute N X) :
      generator (M + N) b d X = generator M b d X := by
    simp only [generator_apply, add_mul, mul_add, hN.eq]
    abel
  rw [← Finset.sum_filter_add_sum_filter_not S p h, cancel _ _ he]

theorem generator_near (S : Finset ℤ) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : Near h c 0 b) (hd : Near h c 0 d) (hx : Near h c m X) :
    Near h c (m+1) (generator (∑ i ∈ S, h i) b d X) := by
  rw [generator_truncate _ _ _ hx]
  refine near_gen (near_sum hc ?_) (hb.mono (by omega)) (hd.mono (by omega))
    (hx.mono (by omega))
  intro i hi
  simpa only [Nat.cast_add, Nat.cast_one] using (Finset.mem_filter.mp hi).2

/-- Exactly the first `r` Taylor coefficients depend only on the terms at
distance strictly smaller than `r` from the insertion. -/
theorem generator_pow_eq (S S' : Finset ℤ) (r : ℕ)
    (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : Near h c 0 b) (hd : Near h c 0 d)
    (heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S'))
    (k : ℕ) (hx : Near h c m X) (hk : m+k < r) :
    (generator (∑ i ∈ S, h i) b d ^ k) X =
      (generator (∑ i ∈ S', h i) b d ^ k) X := by
  induction k generalizing X m with
  | zero => simp
  | succ k ih =>
    have hfilter : S.filter (fun i => |i-c| ≤ (m : ℤ)+1) =
        S'.filter (fun i => |i-c| ≤ (m : ℤ)+1) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      by_cases hi : |i-c| ≤ (m : ℤ)+1
      · rw [heq i (by omega)]
      · simp [hi]
    have he : generator (∑ i ∈ S, h i) b d X = generator (∑ i ∈ S', h i) b d X := by
      rw [generator_truncate _ _ _ hx, generator_truncate S' _ _ hx, hfilter]
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, he]
    exact ih (generator_near S' hc hb hd hx) (by omega)

private theorem generator_norm (H b d X : A) :
    ‖generator H b d X‖ ≤ (2 * ‖H‖ + ‖b‖ + ‖d‖) * ‖X‖ := by
  rw [generator_apply]
  calc
    _ ≤ ‖(H + b)*X‖ + ‖X*(H + d)‖ := norm_sub_le _ _
    _ ≤ ‖H + b‖ * ‖X‖ + ‖X‖ * ‖H + d‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (‖H‖ + ‖b‖) * ‖X‖ + ‖X‖ * (‖H‖ + ‖d‖) := by
      gcongr <;> exact norm_add_le _ _
    _ = _ := by ring

omit [NormedAlgebra ℝ A] in
private theorem sum_norm (T : Finset ℤ) (hh : ∀ i, ‖h i‖ ≤ K) :
    ‖∑ i ∈ T, h i‖ ≤ (T.card : ℝ) * K := by
  simpa using norm_sum_le_of_le T (f := h) (n := fun _ => K) (fun i _ => hh i)

private theorem inside_card (T : Finset ℤ) (hs : ∀ i ∈ T, |i-c| ≤ (m : ℤ)) :
    T.card ≤ 2*m + 1 := by
  have hsub : T ⊆ Finset.Icc (c - (m : ℤ)) (c + (m : ℤ)) := by
    intro i hi
    have hd := abs_le.mp (hs i hi)
    rw [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  omega

private theorem edge_card (T : Finset ℤ) (hs : ∀ i ∈ T, |i-c| = (m : ℤ)+1) :
    T.card ≤ 2 := by
  have hsub : T ⊆ {c - (m : ℤ) - 1, c + (m : ℤ) + 1} := by
    intro i hi
    have hd := hs i hi
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_cases (i-c) with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- One step. Only the two exterior bonds can increase the support radius.
This is the point where one-dimensional geometry is used. -/
theorem generator_split (S : Finset ℤ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ K) (hbc : Near h c 0 b) (hdc : Near h c 0 d)
    (hx : Near h c m X) :
    ∃ Y Z, generator (∑ i ∈ S, h i) b d X = Y + Z ∧ Near h c m Y ∧ Near h c (m+1) Z ∧
      ‖Y‖ ≤ 4*K*((m:ℝ)+1)*‖X‖ ∧ ‖Z‖ ≤ 4*K*‖X‖ := by
  let T := S.filter (fun i => |i-c| ≤ (m : ℤ)+1)
  let p (i : ℤ) := |i-c| ≤ (m : ℤ)
  let I := T.filter p
  let E := T.filter (fun i => ¬ p i)
  have hI (i : ℤ) (hi : i ∈ I) : |i-c| ≤ (m : ℤ) :=
    (Finset.mem_filter.mp hi).2
  have hE (i : ℤ) (hi : i ∈ E) : |i-c| = (m : ℤ)+1 := by
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hi
    have ht' := (Finset.mem_filter.mp ht).2
    unfold p at hp
    omega
  refine ⟨generator (∑ i ∈ I, h i) b d X, generator (∑ i ∈ E, h i) 0 0 X,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [generator_truncate _ _ _ hx]
    have e : (∑ i ∈ T, h i) = (∑ i ∈ I, h i) + ∑ i ∈ E, h i :=
      (Finset.sum_filter_add_sum_filter_not T p h).symm
    have split_gen (M N : A) :
        generator (M + N) b d X = generator M b d X + generator N 0 0 X := by
      simp only [generator_apply, add_zero, add_mul, mul_add]
      abel
    change generator (∑ i ∈ T, h i) b d X = _
    rw [e, split_gen]
  · exact near_gen (near_sum hc hI) (hbc.mono (Nat.zero_le _)) (hdc.mono (Nat.zero_le _)) hx
  · have hz : Near h c (m+1) 0 := fun _ _ => Commute.zero_right _
    refine near_gen (near_sum hc ?_) hz hz (hx.mono (Nat.le_succ _))
    intro i hi
    rw [Nat.cast_add, Nat.cast_one, hE i hi]
  · have hcard : (I.card : ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast inside_card I hI
    have hnorm := (sum_norm I hh).trans (mul_le_mul_of_nonneg_right hcard hK)
    refine (generator_norm _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
    linarith
  · have hcard : (E.card : ℝ) ≤ 2 := by exact_mod_cast edge_card E hE
    have hnorm := (sum_norm E hh).trans (mul_le_mul_of_nonneg_right hcard hK)
    refine (generator_norm _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
    rw [norm_zero]
    linarith

/-- For every nonnegative Taylor radius, independently of the size of the box. -/
theorem generator_pow_le (S : Finset ℤ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ K) (hbc : Near h c 0 b) (hdc : Near h c 0 d)
    (hx : Near h c m X) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t^k / k.factorial * ‖(generator (∑ i ∈ S, h i) b d ^ k) X‖ ≤
      majorant (4*K) m t * ‖X‖ := by
  induction k generalizing X m t with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      one_apply_eq_self]
    exact le_mul_of_one_le_left (norm_nonneg X) (majorant_one_le _ (by positivity) ht)
  | succ k ih =>
    let L := generator (∑ i ∈ S, h i) b d
    apply majorant_step _ _ _ _ _ (norm_nonneg X) _ t ht
    intro s hs
    obtain ⟨Y,Z,he,hY,hZ,hYn,hZn⟩ := generator_split S hK hh hc hb hd hbc hdc hx
    rw [pow_succ, mul_apply_eq_comp, he, map_add]
    calc
      _ ≤ s^k / k.factorial * (‖(L^k) Y‖ + ‖(L^k) Z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ majorant (4*K) m s * ‖Y‖ + majorant (4*K) (m+1) s * ‖Z‖ := by
        rw [mul_add]
        exact add_le_add (ih hY s hs) (ih hZ s hs)
      _ ≤ majorant (4*K) m s * (4*K*((m:ℝ)+1)*‖X‖) +
          majorant (4*K) (m+1) s * (4*K*‖X‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hYn (majorant_pos _ _ _).le)
          (mul_le_mul_of_nonneg_left hZn (majorant_pos _ _ _).le)
      _ = _ := by ring

/-- A geometric majorant for any prescribed geometric rate. The factor
`(1/2)^k` remains available for absolute summation. -/
theorem generator_term_le (S : Finset ℤ) (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) (hc : ∀ i j, 1 < |i - j| → Commute (h i) (h j))
    (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ K) (hbc : Near h c 0 b) (hdc : Near h c 0 d)
    (hx : Near h c m X) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖(k.factorial : ℝ)⁻¹ • ((generator (∑ i ∈ S, h i) b d ^ k) X)‖ ≤
      majorant (4*K) m (2*u) * ‖X‖ * u⁻¹^k * (1/2 : ℝ)^k := by
  have ht := generator_pow_le S hK hh hc hb hd hbc hdc hx k (2*u) (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let M := ‖(generator (∑ i ∈ S, h i) b d ^ k) X‖
  calc
    _ = ((2*u)^k / k.factorial * M) * u⁻¹^k * (1/2 : ℝ)^k := by
      rw [mul_pow, inv_pow, one_div, inv_pow]
      change _ * M = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)

end Hubbard.ExpLocality

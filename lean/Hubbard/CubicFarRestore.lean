module

public import Hubbard.CubicFarMask

/-!
# Restoring the actual three-site words on the retained part

The first coefficient is the forward difference off the current bond.
The last-current term has exactly zero contraction error. The old
coordinate derivative may be represented by either a difference or a
derivative profile.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many Filter

variable {p : Model} {m n : ℕ} {u ℓ D M R : ℝ} {f : Profile m}
  {G : OldSites m → Kernel}

theorem relSum_agree {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (D ℓ : ℝ) (v w : ℤ → ℤ → ℤ → OldSites m → V)
    (h : ∀ r s t, G t 0 r s ≠ 0 → v 0 r s t = w 0 r s t) :
    relSum D ℓ G v = relSum D ℓ G w := by
  unfold relSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  by_cases hn : G t 0 r s = 0
  · rw [hn,zero_smul,zero_smul]
  · rw [h r s t hn]

def spinRetained (u ℓ : ℝ) (f : Profile m) :=
  retain u (fun t => ordered (unpacked gevreyCutoff ℓ f t))

def jsRetained (u ℓ : ℝ) (f : Profile m) :=
  retain u (fun t => off (unpacked gevreyCutoff ℓ f t))

def lastRetained (u ℓ : ℝ) (f : Profile m) :=
  retain u (fun t => lastCoeff (unpacked gevreyCutoff ℓ f t))

theorem restore_spin (hh : p.h = 0) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hn : (n:ℝ) ≤ u) (hf : ∀ x, |f x| ≤ M) (ℓ : ℝ)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ (spinRetained u ℓ f) (fun x y z => attach p b a q (spinTriple hh x y z)) -
      relSum D ℓ (spinRetained u ℓ f)
        (fun x y z => attach p b a q (COp x y * spinAxis .y z))‖ ≤
          farTotal p m (farRadius D ℓ) n * M := by
  have he := relSum_agree (G := spinRetained u ℓ f) D ℓ
    (fun x y z => attach p b a q (crossSpin x y z))
    (fun x y z => attach p b a q (COp x y * spinAxis .y z)) (by
      intro r s t h
      obtain ⟨_,_,hs,_,he⟩ := retain_separated hu h
      rw [crossSpin_product hs he])
  rw [← he]
  refine spin_far_sum hh hD (le_farRadius D ℓ) ((abs_nonneg _).trans (hf 0)) ?_ ?_ b a q
  · exact fun r s t => (retain_le _ _ _ _ _ _).trans (ordered_value hf ℓ t 0 r s)
  · intro r s t h
    obtain ⟨hh,hg⟩ := retain_support (zero_lt_one.trans_le hu) h
    refine ⟨?_,hn.trans (by simpa using hg.le)⟩
    by_contra he
    exact hh (ite_eq_right he)

theorem restore_js (hh : p.h = 0) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hn : (n:ℝ) ≤ u) (hf : ∀ x, |f x| ≤ M) (ℓ : ℝ)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relSum D ℓ (jsRetained u ℓ f) (fun x y z => attach p b a q (jsTriple hh z x y)) -
      relSum D ℓ (jsRetained u ℓ f)
        (fun x y z => attach p b a q (JSOp x y * spinAxis .y z))‖ ≤
          farTotal p m (farRadius D ℓ) n * (2*M) := by
  have he := relSum_agree (G := jsRetained u ℓ f) D ℓ
    (fun x y z => attach p b a q (jsSpin z x y))
    (fun x y z => attach p b a q (JSOp x y * spinAxis .y z)) (by
      intro r s t h
      obtain ⟨_,_,hs,hs',he⟩ := retain_separated hu h
      rw [jsSpin_product hs (by simpa using hs') he])
  rw [← he]
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  refine js_far_sum hh hD (le_farRadius D ℓ) (by positivity) ?_ ?_ b a q
  · exact fun r s t => (retain_le _ _ _ _ _ _).trans (off_value hf ℓ t 0 r s)
  · intro r s t h
    obtain ⟨hr,hr',_⟩ := retain_separated hu h
    exact ⟨hr,hr',hn.trans (by
      simpa using (retain_support (zero_lt_one.trans_le hu) h).2.le)⟩

theorem restore_last (hh : p.h = 0) (hu : 1 ≤ u) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    relSum D ℓ (lastRetained u ℓ f) (fun x y z => attach p b a q (lastTriple hh y z x)) =
      relSum D ℓ (lastRetained u ℓ f)
        (fun x y z => attach p b a q (COp y z * currentAxis .y x)) := by
  apply relSum_agree
  intro r s t h
  obtain ⟨hr,hr',hs,hs',_⟩ := retain_separated hu h
  have hlt : r < s := by
    by_contra he
    exact (retain_support (zero_lt_one.trans_le hu) h).1 (ite_eq_right he)
  rw [lastTriple_eq hh hlt,crossCurrent_product hr (by simpa using hr') hs (by simpa using hs')]

def FarScale (p : Model) (N : ℕ) (R : ℝ) : Prop :=
  1 ≤ R ∧ ∀ (m : ℕ) (D ℓ : ℝ), (m:ℝ) ≤ 10 * Real.log R →
    0 ≤ D → D ≤ R → 0 ≤ ℓ → ℓ ≤ R →
    R^N * farTotal p m (farRadius D ℓ) ⌊R^(1/4:ℝ)⌋₊ ≤ 1

theorem farScale_eventually (p : Model) (N : ℕ) : ∀ᶠ R : ℝ in atTop, FarScale p N R := by
  filter_upwards [farRadius_small p N (show (0:ℝ) < 10 by norm_num) zero_lt_one
    (show (0:ℝ) < 1/4 by norm_num),eventually_ge_atTop 1] with R h hr
  refine ⟨hr,fun m D ℓ hm hD hD' hℓ hℓ' => ?_⟩
  simpa only [one_mul] using h m D ℓ hm hD (by linarith) hℓ (by linarith)

variable {N : ℕ}

theorem FarScale.restore (hs : FarScale p N R) (hh : p.h = 0)
    (hm : (m:ℝ) ≤ 10 * Real.log R) (hD : 0 ≤ D) (hD' : D ≤ R)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ R) (hu : R^(1/4:ℝ) ≤ u) (hf : GridBound none f M)
    (b : Axis) (a : Fin m → Axis) :
    R^N * ‖relSum D ℓ (jsRetained u ℓ f) (fun x y z => attach p b a none (jsTriple hh z x y)) -
      relSum D ℓ (jsRetained u ℓ f)
        (fun x y z => attach p b a none (JSOp x y * spinAxis .y z))‖ ≤ 2*M ∧
    relSum D ℓ (lastRetained u ℓ f) (fun x y z => attach p b a none (lastTriple hh y z x)) =
      relSum D ℓ (lastRetained u ℓ f)
        (fun x y z => attach p b a none (COp y z * currentAxis .y x)) ∧
    ∀ i : Fin m,
    R^N * ‖relSum D ℓ (spinRetained u ℓ (oldStep i f))
        (fun x y z => attach p b a (some i) (spinTriple hh x y z)) -
      relSum D ℓ (spinRetained u ℓ (oldStep i f))
        (fun x y z => attach p b a (some i) (COp x y * spinAxis .y z))‖ ≤ 2*M := by
  have hR := zero_le_one.trans hs.1
  have h := (Real.one_le_rpow hs.1 (show (0:ℝ) ≤ 1/4 by norm_num)).trans hu
  have hn := (Nat.floor_le (Real.rpow_nonneg hR (1/4:ℝ))).trans hu
  have hk : R^N * (farTotal p m (farRadius D ℓ) ⌊R^(1/4:ℝ)⌋₊ * (2*M)) ≤ 2*M := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) hf.nonneg)
      (hs.2 m D ℓ hm hD hD' hℓ hℓ')
  refine ⟨(mul_le_mul_of_nonneg_left (restore_js hh hD h hn hf.value ℓ b a none)
    (by positivity)).trans hk,restore_last hh h D ℓ f b a none,fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_left (restore_spin hh hD h hn (oldStep_value hf.value i)
    ℓ b a (some i)) (by positivity)).trans hk

end Hubbard.Line.Cubic

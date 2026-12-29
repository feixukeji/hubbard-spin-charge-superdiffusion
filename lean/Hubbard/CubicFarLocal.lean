module

public import Hubbard.CubicOrbit
public import Hubbard.CubicLayers

/-!
# Residual pair contractions on separated triples

The number of old sites is arbitrary. All estimates on the projection
are obtained from a specific interval containing the surviving operator
and all old sites, so no continuity of its algebraic extension is used.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many CARTrace

variable {p : Model} {m n L : ℕ} {r s : ℤ} {A : ChainAlg}

def farInterval (L : ℕ) : Set ℤ := Set.Icc (-((L:ℤ)+1)) ((L:ℤ)+1)

theorem around_far {x : ℤ} (hx : x.natAbs ≤ L) : around x 1 ⊆ farInterval L := by
  intro a ha
  simp only [around,farInterval,Set.mem_Icc] at ha ⊢
  omega

theorem far_spin_mem {x : ℤ} (a : Axis) (hx : x.natAbs ≤ L) :
    spinAxis a x ∈ alg annihilate (farInterval L) :=
  alg_mono (around_far hx) (evenAlg_le (spinAxis_even a x))

theorem far_current_mem {x : ℤ} (a : Axis) (hx : x.natAbs ≤ L) :
    currentAxis a x ∈ alg annihilate (farInterval L) :=
  alg_mono (around_far hx) (evenAlg_le (currentAxis_even a x))

def farCost (p : Model) (m L n : ℕ) : ℝ :=
  Real.sqrt (momentumBound p * (2*((L:ℝ)+1)+1)) * (32*rate p^n * siteNorm p^m)

theorem farCost_nonneg (p : Model) (m L n : ℕ) : 0 ≤ farCost p m L n := by
  have h := rate_pos p
  have hh := zero_le_one.trans (one_le_siteNorm p)
  unfold farCost
  positivity

theorem project_far (hh : p.h = 0) (b : Axis) (a : Fin m → Axis)
    (q : Option (Fin m)) {t : OldSites m} (ht : ∀ i, (t i).natAbs ≤ L)
    (hA : A ∈ alg annihilate (farInterval L)) (he : ‖A‖ ≤ 32*rate p^n) :
    ‖project p (orient b A * spinWord p a q t)‖ ≤ farCost p m L n := by
  have hw : spinWord p a q t ∈ alg annihilate (farInterval L) :=
    word_mem (X := siteBlock p hh a q t) (fun i => around_far (ht i))
  have hX := mul_mem (orient_alg b hA) hw
  rw [project_eq (alg_mem_span p hX)]
  refine (norm_vector_le p 0 (l := -((L:ℤ)+1)) (r := (L:ℤ)+1) hX).trans ?_
  rw [show ((L:ℤ)+1 - -((L:ℤ)+1)).natAbs = 2*(L+1) by omega]
  push_cast
  have hx : ‖orient b A‖ ≤ 32*rate p^n := by
    rw [(StarAlgEquiv.isometry (orient b)).norm_map_of_map_zero (map_zero _)]
    exact he
  exact mul_le_mul_of_nonneg_left (norm_mul_le_of_le hx (norm_word (siteBlock p hh a q t)))
    (Real.sqrt_nonneg _)

theorem far_smul {x : ℤ} (p : Model) (hx : n ≤ x.natAbs) (hA : ‖A‖ ≤ 2) :
    ‖densityPair p .spin x • A‖ ≤ 16*rate p^n := by
  rw [norm_smul]
  refine (mul_le_mul ((densityPair_bound p .spin x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (rate_pos p).le
      (rate_lt_one p).le hx) (by norm_num))) hA (norm_nonneg _) ?_).trans_eq (by ring)
  exact mul_nonneg (by norm_num) (pow_nonneg (rate_pos p).le _)

theorem project_spin_far (hh : p.h = 0) (b : Axis) (a : Fin m → Axis)
    (q : Option (Fin m)) {t : OldSites m} (ht : ∀ i, (t i).natAbs ≤ L)
    (hr : r.natAbs ≤ L) (h : 0 < r) (hs : n ≤ s.natAbs) (hd : n ≤ (s-r).natAbs) :
    ‖project p (orient b (spinTriple hh 0 r s) * spinWord p a q t) -
      project p (orient b (crossSpin 0 r s) * spinWord p a q t)‖ ≤ farCost p m L n := by
  rw [← map_sub,← sub_mul,← map_sub,spinTriple_eq hh h, sub_right_comm,sub_self,zero_sub,
    sub_zero]
  apply project_far hh b a q ht
  · apply neg_mem
    exact sub_mem ((alg _ _).smul_mem (far_spin_mem _ (by simp)) _)
      ((alg _ _).smul_mem (far_spin_mem _ hr) _)
  · rw [norm_neg]
    exact (norm_sub_le ..).trans ((add_le_add (far_smul p hd (norm_spinAxis_le ..))
      (far_smul p hs (norm_spinAxis_le ..))).trans_eq (by ring))

theorem project_js_far (hh : p.h = 0) (b : Axis) (a : Fin m → Axis)
    (q : Option (Fin m)) {t : OldSites m} (ht : ∀ i, (t i).natAbs ≤ L)
    (h : r ≠ 0) (h' : r ≠ 1) (hd : n ≤ (s-r).natAbs) :
    ‖project p (orient b (jsTriple hh s 0 r) * spinWord p a q t) -
      project p (orient b (jsSpin s 0 r) * spinWord p a q t)‖ ≤ farCost p m L n := by
  rw [← map_sub,← sub_mul,← map_sub,jsTriple_eq hh h (by simpa using h'),
    sub_right_comm,sub_self,zero_sub]
  apply project_far hh b a q ht
  · exact neg_mem ((alg _ _).smul_mem (far_current_mem _ (by simp)) _)
  · rw [norm_neg]
    exact (far_smul p hd (norm_currentAxis_le ..)).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (pow_nonneg (rate_pos p).le _))

theorem gap_cast {x : ℤ} (hx : (n:ℝ) ≤ |(x:ℝ)|) : n ≤ x.natAbs := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hx
  exact_mod_cast hx

theorem gap_offsets (h : (n:ℝ) ≤ minGap 0 r s) :
    n ≤ r.natAbs ∧ n ≤ s.natAbs ∧ n ≤ (s-r).natAbs := by
  simp only [minGap,sub_zero,le_min_iff] at h
  exact ⟨gap_cast h.1.1,gap_cast h.1.2,gap_cast (by rw [Int.cast_sub]; exact h.2)⟩

end Hubbard.Line.Cubic

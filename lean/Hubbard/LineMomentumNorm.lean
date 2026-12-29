module

public import Hubbard.LineMomentumIntegral
public import Hubbard.LineBandProduct

/-!
# Momentum seminorm on exponentially approximable observables

The Fourier fibre realizes the seminorm on the algebra itself. A single
summable majorant for all half-line differences works for every observable
with the same interval and exponential approximation constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Hubbard.Line
open CARTrace GNS

variable {a b c d : ℤ} {A B : ChainAlg} {M N S : ℝ}

namespace LR

theorem Truncations.approx {f : ℕ → ChainAlg} (h : Truncations a b M S A f) :
    Approx a b (max M S) A := by
  refine ⟨h.bound.trans (le_max_left ..), fun r => ⟨_, h.mem r, (h.error r).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

theorem Approx.mono (h : Approx a b M A) (hl : c ≤ a) (hr : b ≤ d) (hm : M ≤ N) :
    Approx c d N A := by
  refine ⟨h.bound.trans hm, fun r => ?_⟩
  obtain ⟨U,hu,he⟩ := h.approx r
  exact ⟨U, alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hu,
    he.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)⟩

theorem Approx.local_of_mem (h : A ∈ alg annihilate (Set.Icc a b)) :
    Approx a b ‖A‖ A := by
  refine ⟨le_rfl, fun r => ⟨_,expanded_mem h,?_⟩⟩
  rw [sub_self, norm_zero]
  positivity

theorem Approx.add (h : Approx a b M A) (g : Approx c d N B) :
    Approx (min a c) (max b d) (M+N) (A+B) := by
  refine ⟨norm_add_le_of_le h.bound g.bound, fun r => ?_⟩
  obtain ⟨U,hu,he⟩ := h.approx r
  obtain ⟨V,hv,hf⟩ := g.approx r
  refine ⟨U+V,add_mem (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hu)
    (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hv),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact norm_add_le_of_le he hf

theorem Approx.sub (h : Approx a b M A) (g : Approx c d N B) :
    Approx (min a c) (max b d) (M+N) (A-B) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add h.bound g.bound), fun r => ?_⟩
  obtain ⟨U,hu,he⟩ := h.approx r
  obtain ⟨V,hv,hf⟩ := g.approx r
  refine ⟨U-V,sub_mem (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hu)
    (alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) hv),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add he hf)

theorem Approx.smul (h : Approx a b M A) (z : ℂ) : Approx a b (‖z‖*M) (z • A) := by
  refine ⟨by rw [norm_smul]; exact mul_le_mul_of_nonneg_left h.bound (norm_nonneg _), fun r => ?_⟩
  obtain ⟨U,hu,he⟩ := h.approx r
  refine ⟨_,(alg annihilate _).smul_mem hu z,?_⟩
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem Approx.sum {ι : Type*} {s : Finset ι} {f : ι → ChainAlg} {D : ι → ℝ}
    (h : ∀ i ∈ s, Approx a b (D i) (f i)) :
    Approx a b (∑ i ∈ s, D i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_of_mem (a := a) (b := b) (zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa only [min_self, max_self] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable (p : Model)

theorem Approx.F_bound (h : Approx a b M A) (m : ℤ) :
    ‖F p m (ket p A)‖ ≤ ratio p ^ (m.natAbs-(a.natAbs+b.natAbs+1)) * (5*M) := by
  let s := (m.natAbs - (a.natAbs+b.natAbs)) / 2
  let r := a.natAbs+b.natAbs+s
  have hm := (norm_nonneg _).trans h.bound
  obtain ⟨U,hu,he⟩ := h.approx s
  have hU : U ∈ alg annihilate (Set.Icc (-r:ℤ) r) :=
    alg_mono (Set.Icc_subset_Icc (by unfold r; omega) (by unfold r; omega)) hu
  have he' : ‖A-U‖ ≤ M * ratio p ^ (3*s) :=
    he.trans (mul_le_mul_of_nonneg_left (exp_le_ratio p s) hm)
  have hn : ‖ket p U‖ ≤ 2*M := by
    have ht := norm_le_norm_sub_add U A
    rw [norm_sub_rev] at ht
    refine (norm_ket_le p U).trans ?_
    linarith [h.bound, mul_le_of_le_one_right hm (pow_le_one₀ (ratio_pos p).le
      (ratio_lt_one p).le (n := 3*s))]
  have hf : ‖F p m (ket p U)‖ ≤ ratio p ^ (3*s) * (2 * (2*M)) :=
    (local_F_decay p hU m).trans (mul_le_mul
      ((pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le
        (show s ≤ m.natAbs-r by unfold r s; omega)).trans (rate_le_ratio p s))
      (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity) (pow_nonneg (ratio_pos p).le _))
  have hg := (norm_F_le p m (ket p (A-U))).trans ((norm_ket_le p _).trans he')
  rw [map_sub,map_sub] at hg
  refine (norm_le_norm_sub_add _ (F p m (ket p U))).trans ((add_le_add hg hf).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (ratio_pos p).le
    (ratio_lt_one p).le (show m.natAbs-(a.natAbs+b.natAbs+1) ≤ 3*s by unfold s; omega))
    (by positivity))
  exact le_of_eq (by ring)

theorem Approx.regular (h : Approx a b M A) : Regular p (ket p A) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.F_bound p)
    ((hasSum_ratio p _).mul_right _).summable

end LR

variable (p : Model) (k : ℝ)

theorem momentumNorm_eq_fiber (ha : Regular p (ket p A)) :
    momentumNorm p k A = ‖fiber p k (ket p A)‖ := by
  rw [momentumNorm, ← inner_fiber_ket p k ha ha, ← Real.sqrt_sq (norm_nonneg (fiber p k (ket p A)))]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

theorem momentumNorm_add_le (ha : Regular p (ket p A)) (hb : Regular p (ket p B)) :
    momentumNorm p k (A+B) ≤ momentumNorm p k A + momentumNorm p k B := by
  have hc : Regular p (ket p (A+B)) := by rw [map_add]; exact ha.add p hb
  rw [momentumNorm_eq_fiber p k hc, momentumNorm_eq_fiber p k ha, momentumNorm_eq_fiber p k hb,
    map_add, fiber_add p k ha hb]
  exact norm_add_le _ _

theorem momentumNorm_sub_le (ha : Regular p (ket p A)) (hb : Regular p (ket p B)) :
    momentumNorm p k (A-B) ≤ momentumNorm p k A + momentumNorm p k B := by
  have hc : Regular p (ket p (A-B)) := by rw [map_sub]; exact ha.sub p hb
  rw [momentumNorm_eq_fiber p k hc, momentumNorm_eq_fiber p k ha, momentumNorm_eq_fiber p k hb,
    map_sub, fiber_sub p k ha hb]
  exact norm_sub_le _ _

theorem momentumNorm_smul (ha : Regular p (ket p A)) (z : ℂ) :
    momentumNorm p k (z • A) = ‖z‖ * momentumNorm p k A := by
  have hc : Regular p (ket p (z • A)) := by rw [map_smul]; exact ha.smul p z
  rw [momentumNorm_eq_fiber p k hc, momentumNorm_eq_fiber p k ha, map_smul,
    fiber_smul, norm_smul]

@[simp] theorem momentumNorm_zero : momentumNorm p k 0 = 0 := by
  simp [momentumNorm, momentumPair, pairAt, chainCov]

theorem GNS.Regular.finset_sum {ι : Type*} {s : Finset ι} {f : ι → ChainAlg}
    (h : ∀ i ∈ s, Regular p (ket p (f i))) :
    Regular p (ket p (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Regular]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, map_add]
    exact (h i (Finset.mem_insert_self ..)).add p
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem momentumNorm_sum_le {ι : Type*} {s : Finset ι} {f : ι → ChainAlg}
    (h : ∀ i ∈ s, Regular p (ket p (f i))) :
    momentumNorm p k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, momentumNorm p k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh : ∀ j ∈ s, Regular p (ket p (f j)) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (momentumNorm_add_le p k (h i (Finset.mem_insert_self ..))
      (Regular.finset_sum p hh)).trans (add_le_add le_rfl (ih hh))

theorem momentumNorm_vector (ha : A ∈ lineSpan p) :
    momentumNorm p k A = ‖vector p k ha‖ := by
  rw [momentumNorm, ← norm_sq_vector p k ha, Real.sqrt_sq (norm_nonneg _)]

theorem momentumNorm_integrated (ha : A ∈ alg annihilate (Set.Icc a b)) (t : ℝ) :
    momentumNorm p k (∫ s in (0:ℝ)..t, flow p s A) =
      ‖integrated (fun s => modeFlow p k s (vector p k (alg_mem_span p ha))) t‖ := by
  rw [momentumNorm, momentumPair_integrated p k ha]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

end Hubbard.Line

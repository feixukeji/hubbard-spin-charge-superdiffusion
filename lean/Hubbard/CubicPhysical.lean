module

public import Hubbard.LineManyReal
public import Hubbard.CubicPairOrbit
public import Hubbard.CubicSeparated
public import Hubbard.CubicColon
public import Hubbard.LineMomentumNorm

/-!
# Physical current with an arbitrary number of normalised spins

The exceptional product is an actual operator at the specified positions.
Each summand belongs to the local algebra, so projection only uses the
canonical map on the line span. The bound is uniform over all finite
supports of the coefficients.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line.Cubic
open Many CARTrace

variable {p : Model} {C c R M d D z : ℝ} {m j g : ℕ} {f : Profile m}

def physicalCost (p : Model) := Real.sqrt (mixedCost p 2 16)

theorem physicalCost_pos (p : Model) : 0 < physicalCost p :=
  Real.sqrt_pos.mpr (mixedCost_pos ..)

def PhysicalScale (p : Model) (C c R : ℝ) : Prop :=
  0 ≤ C*R ∧
  ∀ {m j : ℕ} {β : Type} {s : Finset β}
      {x : β → Fin j ⊕ Fin m → ℤ} {pivot : Fin j ⊕ Fin m}
      (a : Fin m → Axis) (q : Option (Fin m)) (S : Fin j → Block p 2 16),
      (∀ i, (S i).c = 0) → 1 ≤ j → j ≤ 3 → (m:ℝ)+1 ≤ C*Real.log R →
      Set.InjOn x s → (∀ b ∈ s, x b pivot = 0) →
      (∀ b ∈ s, ∀ i, |(x b i:ℝ)| ≤ C*R) →
      (∀ b ∈ s, ∀ i k, i < k → (x b (.inr i):ℝ) + c*R^(1/4:ℝ) ≤ x b (.inr k)) →
      ∀ g : ℕ, g ≤ m →
      (∀ b ∈ s, ∀ i k, if i.val < g then
        (x b (.inr i):ℝ)+c*R^(1/4:ℝ) ≤ x b (.inl k)
        else (x b (.inl k):ℝ)+c*R^(1/4:ℝ) ≤ x b (.inr i)) →
      ∀ (u : β → ℂ) (M : ℝ), 0 ≤ M → (∑ b ∈ s, ‖u b‖^2) ≤ M^2 →
        ‖∑ b ∈ s, u b • project p
          (groupAt S (x b ∘ Sum.inl) * spinWord p a q (x b ∘ Sum.inr))‖ ≤
          physicalCost p * M

theorem physicalScale (p : Model) (hh : p.h = 0) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, PhysicalScale p C c R := by
  filter_upwards [mixed_real p hh (w := 2) (show (1:ℝ) ≤ 16 by norm_num) hC hc,
    eventually_ge_atTop 0] with R h hR
  refine ⟨by positivity,?_⟩
  intro m j β s x pivot a q S hS hj hj' hm hx ha hb ho g hg hd u M hM hu
  have hk := mixedCost_pos p 2 16
  have hw := h a q S hS hj hj' hm hx ha (fun b hbs i => by
    simpa only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] using hb b hbs i)
    ho g hg hd u 0
  let V := fun b => groupAt S (x b ∘ Sum.inl) * spinWord p a q (x b ∘ Sum.inr)
  have hv : ∑ b ∈ s, u b • V b ∈ lineSpan p := by
    refine (lineSpan p).sum_mem fun b _ => (lineSpan p).smul_mem _ (alg_mem_span p
      (mul_mem (evenAlg_le (colon_even _ ?_)) (word_mark_mem p a q _)))
    exact fun _ => Set.subset_univ _
  rw [momentumNorm_vector p 0 hv,← project_eq hv,map_sum] at hw
  simp only [map_smul,V] at hw
  refine le_of_sq_le_sq (hw.trans ?_) (mul_nonneg (physicalCost_pos p).le hM)
  rw [mul_pow,physicalCost,Real.sq_sqrt hk.le]
  exact mul_le_mul_of_nonneg_left hu hk.le

def physicalSlice (p : Model) (s : Finset (OldSites m)) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) (z : ℝ) :=
  ∑ y ∈ s, slice f y z • currentWord p b a 0 y

theorem GridBound.slice (hf : GridBound none f M) (s : Finset (OldSites m)) (z : ℝ) :
    ∑ y ∈ s, ‖Cubic.slice f y z‖^2 ≤ M^2 := by
  let X := fun (y : OldSites m) (i : Option (Fin m)) => i.elim (0:ℤ) y
  have hi : Set.InjOn X s := fun _ _ _ _ h => funext fun i => congrFun h (some i)
  have hb := hf.samples s X hi (fun _ _ => rfl) (fun i => i.elim z (fun _ => 0))
  have he (y : OldSites m) :
      sample (X y) (fun i => i.elim z (fun _ => 0)) = row y z := by
    funext i
    cases i <;> simp [sample,X,row]
  simpa only [Cubic.slice,Complex.norm_real,Real.norm_eq_abs,sq_abs,he] using hb

theorem PhysicalScale.slice_bound (hr : PhysicalScale p C c R)
    (hm : (m:ℝ)+1 ≤ C*Real.log R) (hg : g ≤ m)
    (hf : GridBound none f M) (hs : SpanBound D f) (hd : Separated g d f)
    (hb : D + |z| ≤ C*R) (hgap : c*R^(1/4:ℝ) ≤ d - |z|)
    (s : Finset (OldSites m)) (b : Axis) (a : Fin m → Axis) :
    ‖physicalSlice p s f b a z‖ ≤ physicalCost p * M := by
  let t := s.filter (fun y => slice f y z ≠ 0)
  let X := fun (y : OldSites m) => Sum.elim (fun _ : Fin 1 => (0:ℤ)) y
  have hi : Set.InjOn X t := fun _ _ _ _ h => funext fun i => congrFun h (.inr i)
  have hn (y : OldSites m) (hy : y ∈ t) : slice f y z ≠ 0 := (Finset.mem_filter.mp hy).2
  have hp (y : OldSites m) (hy : y ∈ t) := hd (row y z)
    (fun he => hn y hy (by simp [slice,he]))
  have he : physicalSlice p s f b a z = physicalSlice p t f b a z := by
    unfold physicalSlice
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro y hy hn'
    have h : slice f y z = 0 := by
      by_contra hn''
      exact hn' (Finset.mem_filter.mpr ⟨hy,hn''⟩)
    rw [h,zero_smul]
  rw [he]
  have hw := hr.2 (pivot := .inl 0) a none (fun _ => jBlock p b 0) (fun _ => rfl)
    le_rfl (by decide) hm hi (fun _ _ => rfl) (by
      intro y hy i
      cases i with
      | inl i => simpa [X] using hr.1
      | inr i =>
        change |(y i:ℝ)| ≤ _
        linarith [abs_sub_abs_le_abs_sub (y i:ℝ) z,hs.slice (hn y hy) i])
    (by
      intro y hy i k hik
      have h : (y i:ℝ)+d ≤ y k := (hp y hy).1 i k hik
      change (y i:ℝ)+c*R^(1/4:ℝ) ≤ y k
      linarith [abs_nonneg z]) g hg (by
      intro y hy i k
      have h : if i.val < g then (y i:ℝ)+d ≤ z else z+d ≤ y i := (hp y hy).2 i
      simp only [X,Sum.elim_inr,Sum.elim_inl,Int.cast_zero]
      split <;> rename_i h' <;> simp only [h',ite_true,ite_false] at h <;>
        linarith [le_abs_self z,neg_le_abs z])
    (fun y => slice f y z) M hf.nonneg (hf.slice t z)
  simpa only [X,groupAt,colon_one,Block.shift,jBlock,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,translate_currentAxis,zero_add,physicalSlice,currentWord] using hw

theorem PhysicalScale.physicalWord_bound (hr : PhysicalScale p C c R)
    (hm : (m:ℝ)+1 ≤ C*Real.log R) (hg : g ≤ m)
    (hf : GridBound none f M) (hs : SpanBound D f) (hd : Separated g d f)
    (hb : D ≤ C*R) (hgap : c*R^(1/4:ℝ) ≤ d)
    (b : Axis) (a : Fin m → Axis) :
    ‖physicalWord p D f b a‖ ≤ physicalCost p * M :=
  hr.slice_bound (z := 0) hm hg hf hs hd (by simpa using hb) (by simpa using hgap) (box m D) b a

end Hubbard.Line.Cubic

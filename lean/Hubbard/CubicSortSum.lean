module

public import Hubbard.CubicRebase

/-!
# Equality of the separated relative sum and a physical current word

The two finite windows may differ. The proof extends each sum by zero,
uses a genuine equivalence of the transversals, and restricts back to the
diameter window. Finiteness of each support is checked before using a
series identity.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g K n : ℕ} {δ D d ℓ ε a₀ : ℝ} {lead : Bool} {σ : TripleOrder}
  {F : (InsertSites m → ℝ) → ℝ} {f : Profile m}

theorem relative_window {r : ℤ} (h : |(r:ℝ)| ≤ 2*ℓ) : r ∈ window 1 ℓ := by
  have hh : |r| ≤ ⌈1+2*ℓ⌉ := by
    exact_mod_cast (show |(r:ℝ)| ≤ (⌈1+2*ℓ⌉:ℝ) by linarith [Int.le_ceil (1+2*ℓ)])
  rw [window,Finset.mem_Icc]
  have h₁ := abs_le.mp hh
  omega

theorem relSum_tsum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : ℤ → ℤ → ℤ → OldSites m → V)
    (hℓ : 0 ≤ ℓ) (hs : SpanBound D F)
    (hdiam : ∀ u, F u ≠ 0 → diameter (u (.inl 0)) (u (.inl 1)) (u (.inl 2)) ≤ 2*ℓ) :
    relSum D ℓ (relativeCoeff F) v =
      ∑' u : RelativeSites m, relativeCoeff F u.2.2 0 u.1 u.2.1 • v 0 u.1 u.2.1 u.2.2 := by
  let s := window 1 ℓ ×ˢ (window 1 ℓ ×ˢ box m (D+(2*ℓ+3)))
  have hm (u : RelativeSites m) (hu : relativeCoeff F u.2.2 0 u.1 u.2.1 ≠ 0) : u ∈ s := by
    let y := fun i => (relativeLift u i:ℝ)
    have hy : F y ≠ 0 := fun he => hu (by change (F y:ℂ) = 0; rw [he,Complex.ofReal_zero])
    have h₀ : y (.inl 0) = 0 := Int.cast_zero
    have hh := hdiam y hy
    rw [h₀,diameter,sub_zero,sub_zero] at hh
    have h := (max_le_iff.mp (max_le_iff.mp hh).1)
    refine Finset.mem_product.mpr ⟨relative_window h.1,
      Finset.mem_product.mpr ⟨relative_window h.2,mem_box ?_⟩⟩
    intro i
    have hr := hs y hy (.inr i) (.inl 0)
    rw [h₀,sub_zero] at hr
    exact hr.trans (by linarith)
  rw [tsum_eq_sum (s := s) (f := fun u : RelativeSites m =>
      relativeCoeff F u.2.2 0 u.1 u.2.1 • v 0 u.1 u.2.1 u.2.2) (fun u hu => by
    rw [show relativeCoeff F u.2.2 0 u.1 u.2.1 = 0 from
      by_contradiction fun hn => hu (hm u hn),zero_smul])]
  simp only [s,Finset.sum_product,relSum]

theorem physicalWord_tsum (p : Model) (b : Axis) (a : Fin m → Axis) (hs : SpanBound D f) :
    physicalWord p D f b a = ∑' y : OldSites m, slice f y 0 • currentWord p b a 0 y := by
  symm
  apply tsum_eq_sum
  intro y hy
  have h : slice f y 0 = 0 := by
    by_contra hn
    apply hy
    exact mem_box fun i => by simpa only [sub_zero] using hs.slice hn i
  rw [h,zero_smul]

theorem relativeWord_sum (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (hf : Ranked (insertedRank g σ) δ F) (hd : 2 ≤ δ)
    (hℓ : 0 ≤ ℓ) (hs : SpanBound D F) (hi : Stationary F)
    (hdiam : ∀ u, F u ≠ 0 → diameter (u (.inl 0)) (u (.inl 1)) (u (.inl 2)) ≤ 2*ℓ) :
    relSum D ℓ (relativeCoeff F) (relativeWord p A q) =
      physicalWord p D (rename (childEquiv hg σ q) F) (A q)
        (childAxes (childEquiv hg σ q) A) := by
  let e := childEquiv hg σ q
  rw [relSum_tsum _ hℓ hs hdiam,physicalWord_tsum _ _ _ (hs.rename e),
    ← (relativeEquiv e).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [relativeEquiv_slice hi]
  by_cases h : relativeCoeff F u.2.2 0 u.1 u.2.1 = 0
  · rw [h,zero_smul,zero_smul]
  · rw [relativeEquiv_word p A q hg hf hd u h]

theorem relativeWord_average (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (hf : Separated g (max d a₀) f)
    (hd : 0 < d) (hε : 0 < ε) (he : ε ≤ 1/100) (ha : 2 ≤ a₀)
    (hs : SpanBound (D-d) f) (hi : Stationary f) :
    relSum D (ε*d) (relativeCoeff (insertTriple (avgKernel lead σ K ε d a₀ n) f))
      (relativeWord p A q) =
      physicalWord p D (childProfile hg σ q lead K ε d a₀ n f) (A q)
        (childAxes (childEquiv hg σ q) A) := by
  refine relativeWord_sum p A q hg (hf.insert_average hε he hd)
    (ha.trans (le_max_right ..)) (mul_pos hε hd).le ?_
    (Stationary.insertTriple (avgKernel_translate lead σ K ε d a₀ n) hi) ?_
  · intro x hx i j
    exact (hs.insert_average hε hd x hx i j).trans
      (by linarith [mul_le_mul_of_nonneg_right he hd.le])
  · intro x hx
    rw [insertTriple] at hx
    exact (avgKernel_support (w := []) hε hd (left_ne_zero_of_mul hx)).1

theorem avgKernel_one (hd : 0 < d) (hn : a₀ ≤ dyadic ℓ n) :
    avgKernel lead σ 1 (ℓ/d) d a₀ n = orderedKernel lead σ ℓ n := by
  have hw : width 1 (ℓ/d) d 0 = ℓ := by
    simp [width,fraction,div_mul_cancel₀ _ hd.ne']
  have he : activeWidths 1 (ℓ/d) d a₀ n = {0} := by
    simp [activeWidths,Finset.range_one,hw,hn]
  simp [avgKernel,he,hw]

theorem relativeWord_ordered (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (hf : Separated g (max d a₀) f) (hd : 0 < d) (hℓ : 0 < ℓ)
    (hsmall : ℓ ≤ d/100) (ha : 2 ≤ a₀) (hn : a₀ ≤ dyadic ℓ n)
    (hs : SpanBound (D-d) f) (hi : Stationary f) :
    relSum D ℓ (relativeCoeff (insertTriple (orderedKernel lead σ ℓ n) f))
      (relativeWord p A q) =
      physicalWord p D (rename (childEquiv hg σ q) (insertTriple (orderedKernel lead σ ℓ n) f))
        (A q) (childAxes (childEquiv hg σ q) A) := by
  have he : ℓ/d ≤ 1/100 := (div_le_iff₀ hd).mpr (by linarith)
  have h := relativeWord_average (K := 1) (σ := σ) (n := n) (lead := lead) p A q hg hf hd
    (div_pos hℓ hd) he ha hs hi
  rwa [div_mul_cancel₀ _ hd.ne',childProfile,avgKernel_one hd hn] at h

end Hubbard.Line.Cubic

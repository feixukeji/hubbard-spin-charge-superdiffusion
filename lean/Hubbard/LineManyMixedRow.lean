module

public import Hubbard.LineManyOuterSum
public import Hubbard.LineManySpin
public import Hubbard.ManyColonBound
public import Hubbard.ManyReorder

/-!
# Row bounds with all internal coordinates of a special group

The exceptional index is encoded by none. Its value retains the full
tuple in the colon product. Ordinary sites are indexed by some i.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many

variable {p : Model} {w m j : ℕ} {M : ℝ} {β : Type*} {s : Finset β}

def mixedNorm (p : Model) (M : ℝ) := max (siteNorm p) (5*M^3)

theorem one_le_mixedNorm (p : Model) (M : ℝ) : 1 ≤ mixedNorm p M :=
  (one_le_siteNorm p).trans (le_max_left ..)

def groupAt (S : Fin j → Block p w M) (x : Fin j → ℤ) :=
  colon (fun i => (S i).shift (x i))

theorem shift_shift (Z : Block p w M) (x z : ℤ) :
    (Z.shift x).shift z = Z.shift (x+z) := by
  simp only [Block.shift,add_assoc,← translate_add_apply]

theorem translate_groupAt (S : Fin j → Block p w M) (x : Fin j → ℤ) (z : ℤ) :
    translate z (groupAt S x) = groupAt S (fun i => x i + z) := by
  simp only [groupAt,← colon_shift,shift_shift]

def orderedSites (p : Model) (hf : p.h = 0) (M : ℝ) (a : Fin m → Axis) (q : Option (Fin m))
    (e : Equiv.Perm (Fin m)) (x : Fin j ⊕ Fin m → ℤ) (i : Fin m) :
    Block p 1 (mixedNorm p M) :=
  ⟨x (.inr (e i)), site p a q (e i) (x (.inr (e i))),
    site_mem p a q (e i) _, site_mean p hf a q (e i) _,
    (site_bound p a q (e i) _).trans (le_max_left ..)⟩

def coordType (j : ℕ) : Option (Fin m) → Type
  | none => Fin j → ℤ
  | some _ => ℤ

def encode (e : Equiv.Perm (Fin m)) (x : Fin j ⊕ Fin m → ℤ) :
    ∀ i : Option (Fin m), coordType j i
  | none => fun a => x (.inl a)
  | some i => x (.inr (e i))

theorem encode_injective (e : Equiv.Perm (Fin m)) : Function.Injective (encode (j := j) e) := by
  intro x y h
  funext i
  cases i with
  | inl a => exact congrFun (congrFun h none) a
  | inr i =>
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun h (some k)

theorem encode_inj (e : Equiv.Perm (Fin m)) {x : β → Fin j ⊕ Fin m → ℤ}
    (hx : Set.InjOn x s) {i : Fin j ⊕ Fin m} (ha : ∀ b ∈ s, x b i = 0) :
    Set.InjOn (fun t : β × ℤ => encode e (fun i => x t.1 i + t.2)) (↑s ×ˢ Set.univ) := by
  rintro ⟨b,z⟩ ⟨hb,_⟩ ⟨c,w⟩ ⟨hc,_⟩ h
  have he := encode_injective e h
  have hzw : z = w := by simpa only [ha b hb,ha c hc,zero_add] using congrFun he i
  subst w
  exact Prod.ext (hx hb hc (funext fun k => add_right_cancel (congrFun he k))) rfl

def groupCost (p : Model) (w : ℕ) (M : ℝ) := specialCost (specialRate p) (colonCost p w M)

theorem groupCost_nonneg (p : Model) (w : ℕ) (M : ℝ) : 0 ≤ groupCost p w M :=
  specialCost_nonneg (specialRate_lt_one p) (colonCost_nonneg ..)

variable (S : Fin j → Block p w M) (a : Fin m → Axis) (q : Option (Fin m))
  (e : Equiv.Perm (Fin m))

def mixedRow (S : Fin j → Block p w M) (a : Fin m → Axis) (q : Option (Fin m))
    (e : Equiv.Perm (Fin m)) (x : Fin j ⊕ Fin m → ℤ) :
    ∀ i : Option (Fin m), coordType j i → ℝ
  | none => fun y => ‖state p (star (groupAt S (x ∘ Sum.inl)) * groupAt S y)‖
  | some i => fun y => ‖state p (star (site p a q (e i) (x (.inr (e i)))) * site p a q (e i) y)‖

theorem mixed_rows (hf : p.h = 0) (hM : 1 ≤ M) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hS : ∀ i, (S i).c = 0) {x : β → Fin j ⊕ Fin m → ℤ} (hx : Set.InjOn x s)
    {i : Fin j ⊕ Fin m} (ha : ∀ b ∈ s, x b i = 0) (b : β) :
    let X := fun c => orderedSites p hf M a q e (x c)
    let A := fun c => groupAt S (x c ∘ Sum.inl)
    (∀ c ∈ s, Summable (outerPairs (X b) (X c) (A b) (A c))) ∧
    (∑ c ∈ s, ∑' z, outerPairs (X b) (X c) (A b) (A c) z) ≤
      groupCost p w M * currentCost p := by
  let u : Option (Fin m) → ℝ := fun
    | none => groupCost p w M
    | some k => siteCost p q (e k)
  let K := mixedRow S a q e (x b)
  have h0 : ∀ i y, 0 ≤ K i y := by intro i; cases i <;> exact fun y => norm_nonneg _
  have hs : ∀ i (t : Finset (coordType j i)), (∑ y ∈ t, K i y) ≤ u i := by
    intro i t
    cases i with
    | none =>
      exact colon_rows hM (fun k => (S k).shift (x b (.inl k)))
        (fun y k => (S k).shift (y k)) (by simp [Block.shift,hS]) hj hj' t
    | some k => exact site_sum p hf a q (e k) _ t
  let G := fun t : β × ℤ => encode e (fun i => x t.1 i + t.2)
  obtain ⟨h₁,h₂⟩ := sum_prod_tsum_inj (x := G) h0 hs (encode_inj e hx ha)
  let X := fun c => orderedSites p hf M a q e (x c)
  let A := fun c => groupAt S (x c ∘ Sum.inl)
  have he (c : β) : outerPairs (X b) (X c) (A b) (A c) =
      fun z => ∏ i, K i (G (c,z) i) := by
    funext z
    rw [Fintype.prod_option,mul_comm]
    simp only [outerPairs,pairs,X,A,orderedSites,translate_site,translate_groupAt]
    rfl
  refine ⟨fun c hc => by rw [he]; exact h₁ c hc, ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => by rw [he c])) (h₂.trans ?_)
  rw [Fintype.prod_option]
  change groupCost p w M * (∏ k, siteCost p q (e k)) ≤ _
  rw [Equiv.prod_comp e (siteCost p q)]
  exact mul_le_mul_of_nonneg_left (prod_siteCost p q) (groupCost_nonneg ..)

end Hubbard.Line.Many
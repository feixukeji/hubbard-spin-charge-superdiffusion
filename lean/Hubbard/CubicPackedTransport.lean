module

public import Hubbard.CubicReindex

/-!
# Translating the shifted cubic kernels

We work with the full representative, including its neighbours. Translating
the barycentre of a shifted kernel moves the anchor. Taking the quotient
first removes that anchor even in a finite difference.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {m : ℕ} {D ℓ : ℝ} {f : Profile m} {θ : ℝ → ℝ}
  {a b c : ℤ} {t : OldSites m} {x y z : ℤ}

def unpacked (θ : ℝ → ℝ) (ℓ : ℝ) (f : Profile m) (t : OldSites m) :=
  kernel θ ℓ (slice f t)

def displaced (G : OldSites m → Kernel) (a b c : ℤ) (t : OldSites m) : Kernel :=
  fun x y z => G t (x+a) (y+b) (z+c)

theorem SpanBound.weaken (hf : SpanBound D f) :
    SpanBound (D+1) f := fun x h i j => (hf x h i j).trans (by linarith)

theorem SpanBound.oldStep (hf : SpanBound D f) (i : Fin m) :
    SpanBound (D+1) (Cubic.oldStep i f) := by
  intro x hx j k
  by_cases he : f x = 0
  · have h : f (x + Pi.single (some i) 1) ≠ 0 := fun hn =>
      hx (by simp [Cubic.oldStep,he,hn])
    have hb := abs_le.mp (hf _ h j k)
    have hd (u : Option (Fin m)) :
        (Pi.single (some i) 1 : Option (Fin m) → ℝ) u ∈ Set.Icc (0:ℝ) 1 := by
      by_cases hu : u = some i
      · simp [hu]
      · simp [Pi.single_eq_of_ne hu]
    simp only [Pi.add_apply] at hb
    rw [abs_le]
    constructor <;> linarith [(hd j).1,(hd j).2,(hd k).1,(hd k).2]
  · exact hf.weaken x he j k

theorem neighbour_mem {S : Finset ℤ} (ha : a ∈ Set.Icc (0:ℤ) 1)
    (hx : x+a ∈ S ∧ x+a-1 ∈ S) : x ∈ S := by
  rcases show a = 0 ∨ a = 1 by have := ha.1; have := ha.2; omega with h | h
  · simpa [h] using hx.1
  · simpa [h] using hx.2

theorem offset_mem (ha : a ∈ Set.Icc (0:ℤ) 1) (hb : b ∈ Set.Icc (0:ℤ) 1)
    (h : |((y+b:ℤ):ℝ)-((x+a:ℤ):ℝ)| < 2*ℓ) : y-x ∈ window 1 ℓ := by
  have ha' : (0:ℝ) ≤ a ∧ (a:ℝ) ≤ 1 := by exact_mod_cast (show 0 ≤ a ∧ a ≤ 1 from ha)
  have hb' : (0:ℝ) ≤ b ∧ (b:ℝ) ≤ 1 := by exact_mod_cast (show 0 ≤ b ∧ b ≤ 1 from hb)
  have hc := Int.le_ceil (1+2*ℓ)
  rw [abs_lt] at h
  push_cast at h
  rw [window,Finset.mem_Icc]
  constructor
  · exact_mod_cast (show -(⌈1+2*ℓ⌉:ℝ)-1 ≤ (y:ℝ)-x by linarith)
  · exact_mod_cast (show (y:ℝ)-x ≤ (⌈1+2*ℓ⌉:ℝ) by linarith)

theorem displaced_mem (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (ha : a ∈ Set.Icc (0:ℤ) 1) (hb : b ∈ Set.Icc (0:ℤ) 1) (hc : c ∈ Set.Icc (0:ℤ) 1)
    (h : displaced (packed θ ℓ f) a b c t x y z ≠ 0) :
    x ∈ window 1 ℓ ∧ y ∈ window 1 ℓ ∧ y-x ∈ window 1 ℓ ∧
      z ∈ window 1 ℓ ∧ z-x ∈ window 1 ℓ := by
  have hs := packed_covers hθ hℓ f t
  have hg := kernel_symmetric hθ ℓ (anchored f t)
  have hk := kernel_support hθ hℓ (i := x+a) (j := y+b) (k := z+c) (f := anchored f t) h
  exact ⟨neighbour_mem ha (hs _ _ _ h),neighbour_mem hb (hs.second hg _ _ _ h),
    offset_mem ha hb hk.1,neighbour_mem hc (hs.third hg _ _ _ h),offset_mem ha hc hk.2.1⟩

theorem packed_shift (hf : Stationary f) (θ : ℝ → ℝ) (ℓ : ℝ)
    (t : OldSites m) (x i j k : ℤ) :
    packed θ ℓ f (shifted t x) (x+i) (x+j) (x+k) =
      anchor ((x:ℝ)+center i j k) * unpacked θ ℓ f t i j k := by
  have h : center (x+i) (x+j) (x+k) = (x:ℝ)+center i j k := by
    unfold center
    push_cast
    ring
  simp only [packed,unpacked,kernel,anchored,h,hf.slice,Int.cast_add,
    add_sub_add_left_eq_sub]
  ring

theorem unpacked_mem (hf : SpanBound (D+1) f) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (ha : a ∈ Set.Icc (0:ℤ) 1)
    (h : unpacked θ ℓ f t a y z ≠ 0) : t ∈ box m (D+(2*ℓ+3)) := by
  have ha' : (0:ℝ) ≤ a ∧ (a:ℝ) ≤ 1 := by exact_mod_cast (show 0 ≤ a ∧ a ≤ 1 from ha)
  obtain ⟨h₁,h₂,_,h₃⟩ := kernel_support hθ hℓ (f := slice f t) (i := a) (j := y) (k := z) h
  rw [abs_lt] at h₁ h₂
  rw [show D+(2*ℓ+3) = D+1+(2*ℓ+2) by ring]
  refine row_mem hf ?_ h₃
  rw [center,abs_le]
  constructor <;> linarith

theorem packed_transport (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (ha : a ∈ Set.Icc (0:ℤ) 1) (hb : b ∈ Set.Icc (0:ℤ) 1) (hc : c ∈ Set.Icc (0:ℤ) 1) :
    Transport V D ℓ (displaced (packed θ ℓ f) a b c) (displaced (unpacked θ ℓ f) a b c) := by
  intro v hv
  let G := displaced (packed θ ℓ f) a b c
  let H := displaced (unpacked θ ℓ f) a b c
  have hm (t x y z) (h : G t x y z ≠ 0) := displaced_mem hθ hℓ ha hb hc h
  rw [absSum_offsets G v (fun t x y z h => (hm _ _ _ _ h).2),relSum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  let u := fun x t => v x (x+r) (x+s) t
  have hv' (x : ℤ) (t : OldSites m) : u x (shifted t x) = u 0 t := by
    simp only [u,hv x r s t,zero_add]
  simp only [show ∀ t, v 0 r s t = u 0 t by simp [u]]
  refine orbit_sum _ _ _ (fun x t => G t x (x+r) (x+s)) (fun t => H t 0 r s)
    u (center a (r+b) (s+c)) ?_ ?_ ?_ hv'
  · intro x t h
    obtain ⟨_,_,_,he⟩ := kernel_support hθ hℓ (f := anchored f t)
      (i := x+a) (j := x+r+b) (k := x+s+c) h
    have hz := anchor_support _ (left_ne_zero_of_mul he)
    rw [show D+2 = D+1+1 by ring]
    exact ⟨(hm _ _ _ _ h).1,row_mem hf hz (right_ne_zero_of_mul he)⟩
  · intro t h
    apply unpacked_mem hf hθ hℓ ha (y := r+b) (z := s+c)
    simpa only [H,displaced,zero_add] using h
  · intro x t
    simp only [G,H,displaced,zero_add,add_assoc,packed_shift hi]

end Hubbard.Line.Cubic

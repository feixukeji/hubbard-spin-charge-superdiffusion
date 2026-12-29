module

public import Hubbard.CubicInsertionGeometry

/-!
# Invariants of all nodes obtained by the cubic replacement

The root has no old spins. Every replacement adds two, while the scale
decreases by a factor at least two. The unused part of the span bound
absorbs every displacement of the newly inserted sites.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g K n : ℕ} {R d ε a₀ : ℝ} {lead : Bool} {σ : TripleOrder} {f : Profile m}

/-- Geometric and translation conditions before the cutoff by a finite window. -/
structure Geometry (R a₀ d : ℝ) (g : ℕ) (f : Profile m) : Prop where
  pos : 0 < d
  bound : d ≤ R
  slot : g ≤ m
  ordered : Separated g (max d a₀) f
  span : SpanBound (R-d) f
  depth : (m:ℝ) * Real.log 2 ≤ 2 * Real.log (R/d)
  stationary : Stationary f

theorem Geometry.root (hR : 0 < R) (a₀ c : ℝ) :
    Geometry R a₀ R 0 (fun _ : Option (Fin 0) → ℝ => c) := by
  refine ⟨hR,le_rfl,le_rfl,?_,?_,?_,fun _ _ => rfl⟩
  · exact fun _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · intro x _ i j
    rw [Subsingleton.elim i j,sub_self,abs_zero,sub_self]
  · simp [div_self hR.ne']

theorem Geometry.jet (hf : Geometry R a₀ d g f) (w : List (Option (Fin m))) :
    Geometry R a₀ d g (Cubic.jet w f) where
  pos := hf.pos
  bound := hf.bound
  slot := hf.slot
  ordered := hf.ordered.jet w
  span := hf.span.jet w
  depth := hf.depth
  stationary := jet_translate f hf.stationary w

theorem Geometry.partialAt (hf : Geometry R a₀ d g f) (i : Option (Fin m)) :
    Geometry R a₀ d g (Cubic.partialAt i f) := hf.jet [i]

theorem Geometry.smul (hf : Geometry R a₀ d g f) (c : ℝ) :
    Geometry R a₀ d g (c • f) where
  pos := hf.pos
  bound := hf.bound
  slot := hf.slot
  ordered := fun x hx => hf.ordered x (right_ne_zero_of_mul hx)
  span := fun x hx => hf.span x (right_ne_zero_of_mul hx)
  depth := hf.depth
  stationary := fun x t => congrArg (c * ·) (hf.stationary x t)

theorem Geometry.depth_step (hf : Geometry R a₀ d g f) {b : ℝ} (hb : 0 < b)
    (h : 2*b ≤ d) : ((m+2:ℕ):ℝ) * Real.log 2 ≤ 2 * Real.log (R/b) := by
  have hd := hf.pos
  have hR := hd.trans_le hf.bound
  have h₁ : 2 * (R/d) ≤ R/b := by
    rw [← mul_div_assoc,div_le_div_iff₀ hd hb]
    linarith [mul_le_mul_of_nonneg_left h hR.le]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by norm_num) (by positivity)] at h₂
  push_cast
  linarith [hf.depth]

theorem Geometry.child (hf : Geometry R a₀ d g f) (hε : 0 < ε) (he : ε ≤ 1/100)
    (σ : TripleOrder) (q : InsertSites m) (lead : Bool) (K n : ℕ) :
    Geometry R a₀ (childScale K ε d n) (insertedRank g σ q)
      (childProfile hf.slot σ q lead K ε d a₀ n f) := by
  have hb := childScale_pos K hε hf.pos n
  have hh := childScale_half K hε.le he hf.pos.le n
  refine ⟨hb,(show childScale K ε d n ≤ d by linarith).trans hf.bound,
    insertedRank_le hf.slot σ q,hf.ordered.childProfile hε he hf.pos hf.slot q,?_,
    hf.depth_step hb hh,hf.stationary.childProfile hf.slot q⟩
  intro x hx i j
  have hs := hf.span.childProfile (σ := σ) (lead := lead) (K := K) (a₀ := a₀) (n := n)
    hε hf.pos hf.slot q x hx i j
  linarith [mul_le_mul_of_nonneg_right he hf.pos.le,hf.pos]

theorem Geometry.depth_of_one_le (hf : Geometry R a₀ d g f) (hd : 1 ≤ d) :
    (m:ℝ) * Real.log 2 ≤ 2 * Real.log R := by
  have hR := hf.pos.trans_le hf.bound
  exact hf.depth.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hR hf.pos) (div_le_self hR.le hd)) (by norm_num))

theorem Geometry.stopped_depth (hf : Geometry R a₀ d g f) (hd : 1 ≤ d) :
    ((m+2:ℕ):ℝ) ≤ 2 * Real.log R / Real.log 2 + 2 := by
  push_cast
  exact add_le_add_left ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (hf.depth_of_one_le hd)) _

end Hubbard.Line.Cubic

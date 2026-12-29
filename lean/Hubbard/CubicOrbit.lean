module

public import Hubbard.CubicSlice
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# From a barycentre representative to a current fixed at zero

Everything here is a finite reindexing. Neither the zero-momentum
quotient nor the reindexing requires absolute convergence of a sum
over all translates of an observable.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m : ℕ} {f : Profile m} {D : ℝ} {X : ChainAlg}

def fibre (p : Model) : lineSpan p →ₗ[ℂ] LineHilbert p where
  toFun y := vector p 0 y.property
  map_add' y z := vector_add p 0 y.property z.property
  map_smul' c y := vector_smul p 0 y.property c

/-- Algebraic extension to simplify finite linear combinations. On the
line span it agrees with the canonical quotient. No estimate or translation
identity is used for the extension outside that subspace. -/
def project (p : Model) : ChainAlg →ₗ[ℂ] LineHilbert p :=
  (fibre p).exists_extend.choose

theorem project_eq (hp : X ∈ lineSpan p) : project p X = vector p 0 hp :=
  DFunLike.congr_fun (fibre p).exists_extend.choose_spec ⟨X,hp⟩

theorem project_translate (hp : X ∈ lineSpan p) (x : ℤ) :
    project p (translate x X) = project p X := by
  rw [project_eq (translate_mem_span p x hp),project_eq hp,vector_translate_zero]

theorem project_derives {Y : ChainAlg} (h : Derives p X Y) :
    (yangianFlow p).Generates (project p X) (project p Y) := by
  rw [project_eq h.in_span,project_eq h.derivative_span]
  exact h.generates

theorem project_word (p : Model) (a : Fin m → Axis) (q : Option (Fin m)) (y : OldSites m)
    (x : ℤ) (hX : X ∈ CARTrace.alg annihilate Set.univ) :
    project p (translate x X * spinWord p a q (shifted y x)) =
      project p (X * spinWord p a q y) := by
  unfold shifted
  rw [← translate_word,← map_mul]
  exact project_translate (alg_mem_span p (mul_mem hX (word_mark_mem p a q y))) x

theorem anchor_eq (x : ℤ) (z : ℝ) : anchor ((x:ℝ)+z) = if x = -⌊z⌋ then 1 else 0 := by
  simp only [anchor,Int.floor_intCast_add,eq_neg_iff_add_eq_zero]

def shiftEquiv (x : ℤ) : OldSites m ≃ OldSites m where
  toFun y := shifted y x
  invFun y := shifted y (-x)
  left_inv y := by ext i; simp [shifted]
  right_inv y := by ext i; simp [shifted]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem orbit_sum (s : Finset ℤ) (t u : Finset (OldSites m))
    (h : ℤ → OldSites m → ℂ) (g : OldSites m → ℂ) (v : ℤ → OldSites m → V) (z : ℝ)
    (ht : ∀ x y, h x y ≠ 0 → x ∈ s ∧ y ∈ t)
    (hu : ∀ y, g y ≠ 0 → y ∈ u)
    (he : ∀ x y, h x (shifted y x) = anchor ((x:ℝ)+z) * g y)
    (hv : ∀ x y, v x (shifted y x) = v 0 y) :
    ∑ x ∈ s, ∑ y ∈ t, h x y • v x y = ∑ y ∈ u, g y • v 0 y := by
  have h₁ (x : ℤ) : ∑ y ∈ t, h x y • v x y =
      ∑ y ∈ u, (anchor ((x:ℝ)+z) * g y) • v 0 y := by
    have ha : ∑' y, h x y • v x y = ∑ y ∈ t, h x y • v x y := by
      apply tsum_eq_sum
      intro y hy
      have hz : h x y = 0 := by
        by_contra hn
        exact hy (ht x y hn).2
      rw [hz,zero_smul]
    rw [← ha,← (shiftEquiv x).tsum_eq (fun y => h x y • v x y)]
    change (∑' y, h x (shifted y x) • v x (shifted y x)) = _
    simp only [he,hv]
    apply tsum_eq_sum
    intro y hy
    have hz : g y = 0 := by
      by_contra hn
      exact hy (hu y hn)
    rw [hz,mul_zero,zero_smul]
  simp only [h₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_eq_single (-⌊z⌋)]
  · rw [anchor_eq,ite_eq_left rfl,one_mul]
  · intro x _ hx
    simp only [anchor_eq,ite_eq_right hx,zero_mul,zero_smul]
  · intro hn
    have hz : h (-⌊z⌋) (shifted y (-⌊z⌋)) = 0 := by
      by_contra he'
      exact hn (ht _ _ he').1
    rw [he] at hz
    rw [hz,zero_smul]

theorem row_mem (hf : SpanBound D f) {y : OldSites m} {z E : ℝ}
    (hz : |z| ≤ E) (hy : slice f y z ≠ 0) : y ∈ box m (D+E) := by
  apply mem_box
  intro i
  have he := abs_le.mp (hf.slice hy i)
  rw [abs_le] at hz ⊢
  constructor <;> linarith

theorem weighted_sum {E : ℝ} (hf : SpanBound D f) (hi : Stationary f)
    (s : Finset ℤ) (c : ℂ) (z : ℝ)
    (hs : ∀ (x : ℤ) y, c * anchored f y ((x:ℝ)+z) ≠ 0 → x ∈ s)
    (hz : c ≠ 0 → |z| ≤ E)
    (v : ℤ → OldSites m → V) (hv : ∀ x y, v x (shifted y x) = v 0 y) :
    ∑ x ∈ s, ∑ y ∈ box m (D+2), (c * anchored f y ((x:ℝ)+z)) • v x y =
      ∑ y ∈ box m (D+E), (c * slice f y z) • v 0 y := by
  refine orbit_sum s _ _ _ _ v z ?_ ?_ ?_ hv
  · intro x y h
    have ha : anchored f y ((x:ℝ)+z) ≠ 0 := right_ne_zero_of_mul h
    have h₁ := anchor_support _ (left_ne_zero_of_mul ha)
    exact ⟨hs x y h,row_mem hf (h₁.trans (by norm_num : (1:ℝ) ≤ 2)) (right_ne_zero_of_mul ha)⟩
  · intro y h
    exact row_mem hf (hz (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h)
  · intro x y
    rw [anchored,hi.slice,mul_left_comm]

end Hubbard.Line.Cubic

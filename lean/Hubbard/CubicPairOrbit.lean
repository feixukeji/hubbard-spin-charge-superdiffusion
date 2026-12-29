module

public import Hubbard.CubicOrbit
public import Hubbard.CubicRoot

/-!
# Recovery of a current multiplied by an arbitrary old-spin word

The left endpoint of the recovered bond is fixed at zero. The coefficient
on that transversal is the sum with the signed susceptibility density, not
its absolute value. Both the current and the error are actual zero-momentum
vectors.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m : ℕ} {f : Profile m} {D ℓ : ℝ} {θ : ℝ → ℝ}

def currentWord (p : Model) (b : Axis) (a : Fin m → Axis) (x : ℤ) (y : OldSites m) :=
  project p (currentAxis b x * spinWord p a none y)

theorem currentWord_translate (p : Model) (b : Axis) (a : Fin m → Axis)
    (x : ℤ) (y : OldSites m) :
    currentWord p b a x (shifted y x) = currentWord p b a 0 y := by
  have hm : currentAxis b 0 ∈ CARTrace.alg annihilate Set.univ := by
    rw [← currentAxisAt_eq]
    exact (currentAxisAt_local b 0).mem_alg
  simpa only [currentWord,translate_currentAxis,zero_add] using
    project_word p a none y x hm

theorem axis_recovered_word (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) (y : OldSites m) :
    project p (axisRecovered p (window 1 ℓ) (packed θ ℓ f y) b * spinWord p a none y) =
      ∑ x ∈ window 1 ℓ, recovery p θ ℓ (anchored f y) x • currentWord p b a x y := by
  simp only [axisRecovered,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [recovery_pair p hθ hℓ (packed_covers hθ hℓ f y),smul_smul]
  rfl

theorem recover_offset (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hf : SpanBound D f) (hi : Stationary f) (b : Axis) (a : Fin m → Axis) (r : ℤ) :
    ∑ x ∈ window 1 ℓ, ∑ y ∈ box m (D+2),
      ((bondWeight θ ℓ r:ℂ) * pairCov p r * anchored f y ((x:ℝ)+shiftArg r)) •
        currentWord p b a x y =
    ∑ y ∈ box m (D+(2*ℓ+2)),
      ((bondWeight θ ℓ r:ℂ) * pairCov p r * slice f y (shiftArg r)) •
        currentWord p b a 0 y := by
  refine weighted_sum hf hi _ _ _ ?_ ?_ _ (currentWord_translate p b a)
  · intro x y hn
    refine (packed_covers hθ hℓ f y x (x+1) (x+r) ?_).1
    intro he
    change F (kernel θ ℓ (anchored f y)) x (x+r) = 0 at he
    rw [F_kernel] at he
    exact hn (by rw [mul_right_comm,shiftArg,he,zero_mul])
  · intro hn
    have hr := abs_lt.mp (bondWeight_close hθ hℓ r
      (fun h => hn (by rw [h,Complex.ofReal_zero,zero_mul])))
    rw [shiftArg,abs_le]
    constructor <;> linarith

theorem pair_orbit (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hf : SpanBound D f) (hi : Stationary f) (b : Axis) (a : Fin m → Axis) :
    project p (indexedPair p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) =
      ∑ y ∈ box m (D+(2*ℓ+2)), recovery p θ ℓ (slice f y) 0 • currentWord p b a 0 y := by
  simp only [indexedPair,map_sum,axis_recovered_word p hθ hℓ,recovery,zero_add,
    Finset.sum_smul,smul_eq_mul,← Finset.smul_sum,mul_smul]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa only [mul_smul] using recover_offset p hθ hℓ hf hi b a r

def physicalWord (p : Model) (D : ℝ) (f : Profile m) (b : Axis) (a : Fin m → Axis) :=
  ∑ y ∈ box m D, slice f y 0 • currentWord p b a 0 y

theorem physicalWord_enlarge (p : Model) (hf : SpanBound D f)
    (b : Axis) (a : Fin m → Axis) {E : ℝ} (he : 0 ≤ E) :
    physicalWord p D f b a = physicalWord p (D+E) f b a := by
  have aux (z : ℝ) (hz : 0 ≤ z) :
      ∑' y, slice f y 0 • currentWord p b a 0 y = physicalWord p (D+z) f b a := by
    apply tsum_eq_sum
    intro y hy
    have hn : slice f y 0 = 0 := by
      by_contra hn
      exact hy (row_mem hf (by simpa using hz) hn)
    rw [hn,zero_smul]
  simpa using (aux 0 le_rfl).symm.trans (aux E he)

def pairError (p : Model) (θ : ℝ → ℝ) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :=
  ∑ y ∈ box m (D+(2*ℓ+2)), (recovery p θ ℓ (slice f y) 0 - slice f y 0) •
    currentWord p b a 0 y

theorem pair_split (p : Model) (hθ : Cutoff θ) (hℓ : 0 < ℓ)
    (hf : SpanBound D f) (hi : Stationary f) (b : Axis) (a : Fin m → Axis) :
    project p (indexedPair p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) =
      physicalWord p D f b a + pairError p θ D ℓ f b a := by
  rw [pair_orbit p hθ hℓ hf hi,physicalWord_enlarge p hf b a (show 0 ≤ 2*ℓ+2 by positivity)]
  simp only [physicalWord,pairError,sub_smul,Finset.sum_sub_distrib,add_sub_cancel]

theorem word_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (hf : SpanBound D f) (hi : Stationary f)
    (b : Axis) (a : Fin m → Axis) :
    (yangianFlow p).Generates
      (project p (indexedPrimitive p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a))
      (physicalWord p D f b a + pairError p θ D ℓ f b a +
        project p (indexedResidual p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) +
        project p (indexedOld p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a)) := by
  have h := project_derives (packed_derives hh hu hθ hℓ hf b a)
  rw [map_add,map_add,pair_split p hθ hℓ hf hi] at h
  exact h

end Hubbard.Line.Cubic

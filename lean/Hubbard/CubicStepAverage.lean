module

public import Hubbard.CubicRestoredAverage

/-!
# Averaging the one-step identity in the infinite-chain Hilbert space

Every summand lies in the actual generator domain. The real normalization
of the finite sum acts by the same complex scalar on the leading terms,
so the widths can be combined before the child norms are estimated.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {m K : ℕ} {ε R ρ : ℝ}

def stepError (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :=
  pairError p gevreyCutoff D ℓ f b a + discardedTerms hh D ℓ u f b a +
    taylorError hh D ℓ u f b a + restoreError hh D ℓ u f b a + pairTerms hh D ℓ f b a

theorem stepError_norm (hh : p.h = 0) (D ℓ u : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :
    ‖stepError hh D ℓ u f b a‖ ≤ ‖pairError p gevreyCutoff D ℓ f b a‖ +
      ‖discardedTerms hh D ℓ u f b a‖ + ‖taylorError hh D ℓ u f b a‖ +
      ‖restoreError hh D ℓ u f b a‖ + ‖pairTerms hh D ℓ f b a‖ := by
  unfold stepError
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact norm_add_le _ _

theorem Node.width_generator (x : Node R ρ) (hh : p.h = 0) (hu : p.U ≠ 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) :
    (yangianFlow p).Generates (relPrimitive hh gevreyCutoff R ℓ x.f x.b x.a none)
      (x.J p + restoredLeading p R ℓ u x.f x.b x.a + stepError hh R ℓ u x.f x.b x.a) := by
  have h := relative_generator hh hu gevreyCutoff_cutoff hℓ x.span x.geo.stationary x.b x.a
  rw [add_assoc _ (relResidual _ _ _ _ _ _ _),relative_split hh R ℓ u] at h
  convert h using 1
  unfold Node.J stepError
  abel

theorem norm_average {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → V} {C : ℝ} (hK : 0 < K)
    (h : ∀ j < K, ‖f j‖ ≤ C) :
    ‖(K:ℝ)⁻¹ • (∑ j ∈ Finset.range K, f j)‖ ≤ C := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  rw [norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (K:ℝ)⁻¹),inv_mul_le_iff₀ hk]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j hj => h j (Finset.mem_range.mp hj))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem generates_average {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} {F : CurrentFlow j} {A : V} {U L E : ℕ → V} (hK : 0 < K)
    (h : ∀ n < K, F.Generates (U n) (A + L n + E n)) :
    F.Generates ((K:ℝ)⁻¹ • (∑ n ∈ Finset.range K, U n))
      (A + (K:ℝ)⁻¹ • (∑ n ∈ Finset.range K, L n) + (K:ℝ)⁻¹ • (∑ n ∈ Finset.range K, E n)) := by
  have hs := CurrentFlow.Generates.sum (F := F) (A := U) (B := fun n => A + L n + E n)
    (Finset.range K) (fun n hn => h n (Finset.mem_range.mp hn))
  unfold CurrentFlow.Generates at hs ⊢
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simpa only [map_smul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hk] using! hs.const_smul ((K:ℝ)⁻¹)

theorem ActiveScale.step_average {B : ℝ} (hr : ActiveScale K ε R ρ) (hh : p.h = 0)
    (hu : p.U ≠ 0) (hK : 0 < K) (x : Node R ρ) (hact : R^(1/2:ℝ) < x.d)
    (hp : ∀ j < K, ‖relPrimitive hh gevreyCutoff R (width K ε x.d j) x.f x.b x.a none‖ ≤
      B*x.d*x.M)
    (he : ∀ j < K, ‖stepError hh R (width K ε x.d j)
      (retainedScale (R^(1/4:ℝ)) (width K ε x.d j)) x.f x.b x.a‖ ≤ B*R^(-1/8:ℝ)*x.M) :
    ∃ U E, (yangianFlow p).Generates U (x.J p + (∑ n ∈ Finset.range (lastIndex (R^(1/4:ℝ)) (ε*x.d)+1),
      ∑ σ : TripleOrder, ∑ e : Branch x.m,
      physicalWord p R (e.weight p σ • childProfile x.geo.slot σ e.current e.lead K ε x.d
        (R^(1/4:ℝ)) n (e.source x.f)) (e.axes x.b x.a e.current)
        (childAxes (childEquiv x.geo.slot σ e.current) (e.axes x.b x.a))) + E) ∧
      ‖U‖ ≤ B*x.d*x.M ∧ ‖E‖ ≤ B*R^(-1/8:ℝ)*x.M := by
  let ℓ := width K ε x.d
  let u := fun j => retainedScale (R^(1/4:ℝ)) (ℓ j)
  let U := fun j => relPrimitive hh gevreyCutoff R (ℓ j) x.f x.b x.a none
  let E := fun j => stepError hh R (ℓ j) (u j) x.f x.b x.a
  let L := fun j => restoredLeading p R (ℓ j) (u j) x.f x.b x.a
  have hg := generates_average (F := yangianFlow p) (U := U) (L := L) (E := E) (A := x.J p)
    hK (fun j _ => x.width_generator hh hu (width_pos K hr.positive x.geo.pos j) (u j))
  refine ⟨_,_,?_,norm_average (f := U) hK hp,norm_average (f := E) hK he⟩
  rw [← hr.restoredLeading_average p x hact,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.coe_smul]
  exact hg

end Hubbard.Line.Cubic

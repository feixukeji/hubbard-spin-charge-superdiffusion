module

public import Hubbard.LineMomentum

/-!
# Spatial translations in the momentum completion

Translation is scalar multiplication on the individual fibres. The
sign is fixed by the Fourier character used in the covariance sum.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
variable (p : Model) (k : ℝ) {a b : ChainAlg} {X Y : Family}

theorem vector_sub (ha : a ∈ lineSpan p) (hb : b ∈ lineSpan p) :
    vector p k ((lineSpan p).sub_mem ha hb) = vector p k ha - vector p k hb := by
  rw [eq_sub_iff_add_eq, ← vector_add]
  exact vector_congr _ _ _ _ (sub_add_cancel _ _)

theorem vector_sum {ι : Type*} (s : Finset ι) {f : ι → ChainAlg}
    (h : ∀ i, f i ∈ lineSpan p) :
    vector p k (show (∑ i ∈ s, f i) ∈ lineSpan p from (lineSpan p).sum_mem (fun i _ => h i)) =
      ∑ i ∈ s, vector p k (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.sum_empty]
    exact (vector_congr p k _ _ (Finset.sum_empty : (∑ i ∈ (∅ : Finset ι), f i) = 0)).trans
      (vector_zero p k)
  | insert i s hi ih =>
    conv_rhs => rw [Finset.sum_insert hi, ← ih, ← vector_add]
    exact vector_congr p k _ _ (Finset.sum_insert hi)

def spatialMap (x : ℤ) : ChainAlg →L[ℂ] ChainAlg :=
  { toFun := translate x
    map_add' := map_add _
    map_smul' := map_smul _
    cont := continuous_translate x }

theorem translate_orbit_of_eq (x : ℤ) (hx : Local X) (hy : Local Y)
    (h : translate x (ofQuasi hx.quasi) = ofQuasi hy.quasi) (z : ℂ) :
    translate x (localOrbit p hx z) = localOrbit p hy z := by
  exact congrFun (complex_eq_of_real_eq
    ((spatialMap x).differentiable.comp (hx.entire_localOrbit p)) (hy.entire_localOrbit p)
    (fun t => by
      change translate x (localOrbit p hx t) = _
      rw [localOrbit_real, localOrbit_real, translate_flow, h])) z

theorem translate_mem_span (x : ℤ) (ha : a ∈ lineSpan p) : translate x a ∈ lineSpan p := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨X,hx,z,rfl⟩ := hu
    obtain ⟨Y,hy,he,_⟩ := exists_supported_local
      (translate_mem_alg x hx.mem_alg (U := Set.univ) (fun _ _ => Set.mem_univ _))
    rw [translate_orbit_of_eq p x hx hy he.symm]
    exact orbit_mem_span p hy z
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

theorem momentumPair_translate (a b : ChainAlg) (x : ℤ) :
    momentumPair p k a (translate x b) = phase k (-x) * momentumPair p k a b := by
  rw [momentumPair, momentumPair, ← tsum_mul_left]
  let f := fun y : ℤ => phase k (-x) * (phase k y * pairAt p a b y)
  refine Eq.trans ?_ ((Equiv.addLeft x).tsum_eq f)
  apply tsum_congr
  intro y
  change phase k y * pairAt p a (translate x b) y = f (x+y)
  unfold f pairAt
  rw [← translate_add_apply, ← mul_assoc, ← phase_add, neg_add_cancel_left]

theorem vector_translate (ha : a ∈ lineSpan p) (x : ℤ) :
    vector p k (translate_mem_span p x ha) = phase k (-x) • vector p k ha := by
  apply ext_modeOrbit
  intro X hx z
  rw [modeOrbit, inner_smul_right, inner_vector, inner_vector, momentumPair_translate]

theorem vector_translate_zero (ha : a ∈ lineSpan p) (x : ℤ) :
    vector p 0 (translate_mem_span p x ha) = vector p 0 ha := by
  rw [vector_translate, phase_zero_left, one_smul]

end Hubbard.Line

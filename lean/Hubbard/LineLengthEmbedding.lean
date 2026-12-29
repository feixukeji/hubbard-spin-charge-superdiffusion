module

public import Hubbard.LinePhysicalRead

/-!
# Exact embeddings of the Fock matrices of each physical length

At length 2n the last site of the ambient box is unused. The actual
2n-site algebra still maps isometrically into that box. At length 2n+1
we use the entire box. The images of finite matrices tending in norm to a
given observable have the same Gibbs limit for either boundary condition.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace
variable {n : ℕ}

theorem exists_evenImage (A : Chain.Space (2*n)) : ∃ B, EvenMatches A B := by
  have h : A ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,hi,s,rfl⟩ := h
    exact ⟨_,evenMatch_gen i s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,Matches.one.smul z⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,hy⟩ := h
    obtain ⟨_,hz⟩ := k
    exact ⟨_,hy.add hz⟩
  | mul _ _ _ _ h k =>
    obtain ⟨_,hy⟩ := h
    obtain ⟨_,hz⟩ := k
    exact ⟨_,hy.mul hz⟩
  | star _ _ h =>
    obtain ⟨_,hy⟩ := h
    exact ⟨_,hy.star⟩

theorem evenImage_eq {A : Chain.Space (2*n)} {B : Mat n} (h : EvenMatches A B) :
    (exists_evenImage A).choose = B :=
  (exists_evenImage A).choose_spec.unique_right h (car_chain _) ((car_chain _).reindex (addSite _))

def evenInclusion (n : ℕ) : Chain.Space (2*n) →⋆ₐ[ℂ] Mat n where
  toFun A := (exists_evenImage A).choose
  map_one' := evenImage_eq Matches.one
  map_zero' := evenImage_eq Matches.zero
  map_add' A B := evenImage_eq ((exists_evenImage A).choose_spec.add (exists_evenImage B).choose_spec)
  map_mul' A B := evenImage_eq ((exists_evenImage A).choose_spec.mul (exists_evenImage B).choose_spec)
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact evenImage_eq (Matches.one.smul z)
  map_star' A := evenImage_eq (exists_evenImage A).choose_spec.star

theorem evenInclusion_eq {A : Chain.Space (2*n)} {B : Mat n} (h : EvenMatches A B) :
    evenInclusion n A = B := evenImage_eq h

@[simp] theorem norm_evenInclusion (A : Chain.Space (2*n)) :
    ‖evenInclusion n A‖ = ‖A‖ :=
  (evenMatches_norm_eq (exists_evenImage A).choose_spec).symm

abbrev LengthHom (L : ℕ) := Chain.Space L →⋆ₐ[ℂ] ChainAlg

/-- Isometric inclusion of the true length L finite algebra, with centre ⌊L/2⌋. -/
def lengthEmbed (L : ℕ) : Chain.Space L →⋆ₐ[ℂ] ChainAlg :=
  if h : 2*(L/2) = L then
    cast (congrArg LengthHom h) ((boxEmbed (L/2)).comp (evenInclusion (L/2)))
  else cast (congrArg LengthHom (show 2*(L/2)+1 = L by omega)) (boxEmbed (L/2))

@[simp] theorem lengthEmbed_even (n : ℕ) :
    lengthEmbed (2*n) = (boxEmbed n).comp (evenInclusion n) := by
  rw [lengthEmbed, dite_eq_left (by omega)]
  have he (m : ℕ) (hm : m = n) (h : 2*m = 2*n) :
      cast (congrArg LengthHom h) ((boxEmbed m).comp (evenInclusion m)) =
      (boxEmbed n).comp (evenInclusion n) := by subst m; rfl
  exact he _ (by omega) (by omega)

@[simp] theorem lengthEmbed_odd (n : ℕ) :
    lengthEmbed (2*n+1) = boxEmbed n := by
  rw [lengthEmbed, dite_eq_right (by omega)]
  have he (m : ℕ) (hm : m = n) (h : 2*m+1 = 2*n+1) :
      cast (congrArg LengthHom h) (boxEmbed m) = boxEmbed n := by subst m; rfl
  exact he _ (by omega) (by omega)

theorem lengthEmbed_isometry (L : ℕ) : Isometry (lengthEmbed L) := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, L = 2*n ∨ L = 2*n+1 := ⟨L/2,by omega⟩
  · rw [lengthEmbed_even]
    exact AddMonoidHomClass.isometry_of_norm _ (fun A => by
      rw [StarAlgHom.comp_apply,norm_boxEmbed,norm_evenInclusion])
  · rw [lengthEmbed_odd]
    exact boxEmbed_isometry _

@[simp] theorem norm_lengthEmbed (L : ℕ) (A : Chain.Space L) : ‖lengthEmbed L A‖ = ‖A‖ :=
  (lengthEmbed_isometry L).norm_map_of_map_zero (map_zero _) A

theorem InteriorRead.lengthEmbed_eq {X : Family} (hx : InteriorRead X) :
    ∀ᶠ L in atTop, lengthEmbed L (readAtLength X L) = boxEmbed (L/2) (X (L/2)) := by
  refine length_eventually ?_ ?_
  · filter_upwards [hx] with n hn
    rw [lengthEmbed_even,readAtLength_even,StarAlgHom.comp_apply,evenInclusion_eq hn,
      show 2*n/2 = n by omega]
  · exact Eventually.of_forall fun n => by
      rw [lengthEmbed_odd,readAtLength_odd,show (2*n+1)/2 = n by omega]

theorem InteriorRead.lengthEmbed_limit {X : Family} (hi : InteriorRead X) (hx : Quasi X) :
    Tendsto (fun L => lengthEmbed L (readAtLength X L)) atTop (𝓝 (ofQuasi hx)) := by
  have ht : Tendsto (fun L : ℕ => L/2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop (2*m)).mono fun n hn => by omega
  exact (hx.tendsto_boxEmbed.comp ht).congr' (hi.lengthEmbed_eq.mono fun _ h => h.symm)

theorem lengthEmbed_physicalRead (A : ChainAlg) :
    Tendsto (fun L => lengthEmbed L (physicalRead A L)) atTop (𝓝 A) := by
  simpa only [physicalRead,ofQuasi_realize] using
    (realize_interior A).lengthEmbed_limit (realize_quasi A)

variable {A B : ChainAlg} {X Y : (L : ℕ) → Chain.Space L}

/-- Norm-convergent families in the actual finite Fock algebras. -/
def Represents (X : (L : ℕ) → Chain.Space L) (A : ChainAlg) : Prop :=
  Tendsto (fun L => lengthEmbed L (X L)) atTop (𝓝 A)

theorem physicalRead_represents (A : ChainAlg) : Represents (physicalRead A) A :=
  lengthEmbed_physicalRead A

namespace Represents
theorem add (hx : Represents X A) (hy : Represents Y B) :
    Represents (fun L => X L + Y L) (A+B) :=
  (Tendsto.add hx hy).congr fun _ => (map_add _ _ _).symm

theorem mul (hx : Represents X A) (hy : Represents Y B) :
    Represents (fun L => X L * Y L) (A*B) :=
  (Tendsto.mul hx hy).congr fun _ => (map_mul _ _ _).symm

theorem adjoint (hx : Represents X A) : Represents (fun L => star (X L)) (star A) :=
  (Tendsto.star hx).congr fun _ => (map_star _ _).symm

theorem smul (hx : Represents X A) (z : ℂ) : Represents (fun L => z • X L) (z • A) :=
  (Tendsto.const_smul hx z).congr fun _ => (map_smul _ _ _).symm

theorem dist (hx : Represents X A) (hy : Represents Y B) :
    Tendsto (fun L => ‖X L - Y L‖) atTop (𝓝 ‖A-B‖) := by
  simpa only [← map_sub,norm_lengthEmbed] using (Tendsto.sub hx hy).norm

theorem iff_approximation :
    Represents X A ↔ Tendsto (fun L => ‖X L - physicalRead A L‖) atTop (𝓝 0) := by
  refine ⟨fun hx => ?_,fun h => ?_⟩
  · simpa only [sub_self,norm_zero] using hx.dist (physicalRead_represents A)
  · have ht : Tendsto (fun L => lengthEmbed L (X L) - lengthEmbed L (physicalRead A L))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [← map_sub,norm_lengthEmbed] using h
    simpa only [Represents,sub_add_cancel,zero_add] using ht.add (lengthEmbed_physicalRead A)

end Represents

end Hubbard.Line

module

public import Hubbard.CubicCovariant

/-!
# Rotating the small centred group while leaving the old word fixed

The spin action preserves the even local subalgebra on exactly the same
set of sites. Its restriction to a centred block preserves the amplitude
and the centre, including for the exceptional overlapping term.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open CARTrace Many

variable {p : Model} {w : ℕ} {M : ℝ} {S : Set ℤ} {X : ChainAlg}

theorem rotation_letter (U : Rotation.Group) (h : X ∈ letters annihilate S) :
    ∃ Y ∈ letters annihilate S, ∃ Z ∈ letters annihilate S,
      ∃ c d : ℂ, spinRotation U X = c • Y + d • Z := by
  obtain ⟨i,hi,s,h⟩ := h
  rcases h with rfl | rfl
  · refine ⟨annihilate i .up,⟨i,hi,.up,Or.inl rfl⟩,
      annihilate i .down,⟨i,hi,.down,Or.inl rfl⟩,?_⟩
    rw [spinRotation_annihilate,Rotation.rotate,Rotation.spin_sum]
    exact ⟨_,_,rfl⟩
  · refine ⟨star (annihilate i .up),⟨i,hi,.up,Or.inr rfl⟩,
      star (annihilate i .down),⟨i,hi,.down,Or.inr rfl⟩,?_⟩
    rw [map_star,spinRotation_annihilate,Rotation.rotate,Rotation.spin_sum,
      star_add,star_smul,star_smul]
    exact ⟨_,_,rfl⟩

theorem rotation_even (U : Rotation.Group) (h : X ∈ evenAlg annihilate S) :
    spinRotation U X ∈ evenAlg annihilate S := by
  have ht {A B : ChainAlg} (ha : A ∈ letters annihilate S) (hb : B ∈ letters annihilate S)
      (c d : ℂ) : (c • A) * (d • B) ∈ evenAlg annihilate S := by
    rw [smul_mul_assoc,mul_smul_comm]
    have hab : A*B ∈ evenAlg annihilate S := StarAlgebra.subset_adjoin ℂ _ ⟨A,ha,B,hb,rfl⟩
    exact (evenAlg _ _).smul_mem ((evenAlg _ _).smul_mem hab _) _
  unfold evenAlg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨A,hA,B,hB,rfl⟩ := hx
    obtain ⟨_,ha,_,hb,c,d,h₁⟩ := rotation_letter U hA
    obtain ⟨_,he,_,hf,g,k,h₂⟩ := rotation_letter U hB
    rw [map_mul,h₁,h₂,add_mul,mul_add,mul_add]
    exact add_mem (add_mem (ht ha he _ _) (ht ha hf _ _)) (add_mem (ht hb he _ _) (ht hb hf _ _))
  | algebraMap z =>
    rw [AlgHomClass.commutes]
    exact (evenAlg annihilate S).algebraMap_mem z
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem orient_even (b : Axis) (h : X ∈ evenAlg annihilate S) :
    orient b X ∈ evenAlg annihilate S := by
  cases b
  · exact h
  · exact rotation_even _ h
  · exact rotation_even _ h

def rotBlock (hh : p.h = 0) (b : Axis) (B : Block p w M) : Block p w M where
  c := B.c
  op := orient b B.op
  local_even := orient_even b B.local_even
  centred := (orient_state hh b B.op).trans B.centred
  bound := by
    have he := (StarAlgEquiv.isometry (orient b)).dist_eq B.op 0
    rw [map_zero,dist_zero_right,dist_zero_right] at he
    exact he.trans_le B.bound

variable (hh : p.h = 0) (b : Axis)

theorem rotBlock_shift (B : Block p w M) (x : ℤ) :
    (rotBlock hh b B).shift x = rotBlock hh b (B.shift x) := by
  simp only [rotBlock,Block.shift,orient_translate]

include hh in
theorem rot_raw₂ (A B : ChainAlg) : orient b (raw₂ p A B) =
    raw₂ p (orient b A) (orient b B) := by
  simp only [raw₂,map_sub,map_smul,map_one,← map_mul,orient_state hh]

include hh in
theorem rot_raw₃ (A B C : ChainAlg) : orient b (raw₃ p A B C) =
    raw₃ p (orient b A) (orient b B) (orient b C) := by
  simp only [raw₃,map_sub,map_add,map_smul,map_one,← map_mul,orient_state hh]

theorem rot_colon₂ (A B : Block p w M) : orient b (colon₂ A B) =
    colon₂ (rotBlock hh b A) (rotBlock hh b B) := by
  simp only [colon₂,rotBlock,map_add,map_smul,rot_raw₂ hh]

theorem rot_colon₃ (A B C : Block p w M) : orient b (colon₃ A B C) =
    colon₃ (rotBlock hh b A) (rotBlock hh b B) (rotBlock hh b C) := by
  simp only [colon₃,rotBlock,map_add,map_smul,rot_raw₃ hh]

theorem rot_colon {n : ℕ} (A : Fin n → Block p w M) :
    orient b (colon A) = colon (fun i => rotBlock hh b (A i)) := by
  match n with
  | 0 => exact map_zero _
  | 1 => rfl
  | 2 => exact rot_colon₂ hh b _ _
  | 3 => exact rot_colon₃ hh b _ _ _
  | _+4 => exact map_zero _

end Hubbard.Line.Cubic

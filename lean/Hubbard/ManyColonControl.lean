module

public import Hubbard.ManyMarked

/-!
# Locality, exterior bounds and centering for low-order products
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

structure Controlled {m : ℕ} (x : Fin m → ℤ) (w : ℕ) (A : ChainAlg) (C : ℝ)
    : Prop extends Away x w A C where
  local_even : ∀ {S : Set ℤ}, (∀ i, around (x i) w ⊆ S) → A ∈ evenAlg annihilate S

namespace Controlled
variable {m w : ℕ} {x : Fin m → ℤ} {A B : ChainAlg} {C D : ℝ}

theorem one : Controlled x w 1 1 :=
  ⟨⟨norm_one_line.le,fun g _ => Exterior.one g⟩,fun _ => one_mem _⟩

theorem mono (h : Controlled x w A C) (h' : C ≤ D) : Controlled x w A D :=
  ⟨⟨h.norm.trans h', fun g hg => (h.outside g hg).mono h'⟩,h.local_even⟩

theorem add (h : Controlled x w A C) (k : Controlled x w B D) : Controlled x w (A+B) (C+D) :=
  ⟨⟨norm_add_le_of_le h.norm k.norm,fun g hg => (h.outside g hg).add (k.outside g hg)⟩,
    fun hs => add_mem (h.local_even hs) (k.local_even hs)⟩

theorem sub (h : Controlled x w A C) (k : Controlled x w B D) : Controlled x w (A-B) (C+D) :=
  ⟨⟨norm_sub_le_of_le h.norm k.norm,fun g hg => (h.outside g hg).sub (k.outside g hg)⟩,
    fun hs => sub_mem (h.local_even hs) (k.local_even hs)⟩

theorem mul (h : Controlled x w A C) (k : Controlled x w B D) : Controlled x w (A*B) (C*D) :=
  ⟨⟨norm_mul_le_of_le h.norm k.norm,fun g hg => (h.outside g hg).mul (k.outside g hg)⟩,
    fun hs => mul_mem (h.local_even hs) (k.local_even hs)⟩

theorem adjoint (h : Controlled x w A C) : Controlled x w (star A) C :=
  ⟨⟨by rw [norm_star]; exact h.norm,fun g hg => (h.outside g hg).adjoint⟩,
    fun hs => star_mem (h.local_even hs)⟩

theorem smul (h : Controlled x w A C) (z : ℂ) : Controlled x w (z • A) (‖z‖ * C) :=
  ⟨⟨by rw [norm_smul]; exact mul_le_mul_of_nonneg_left h.norm (norm_nonneg _),
      fun g hg => (h.outside g hg).smul z⟩,fun hs => (evenAlg _ _).smul_mem (h.local_even hs) z⟩

theorem mean (h : Controlled x w A C) (k : Controlled x w B D) (p : Model) :
    Controlled x w (state p A • B) (C*D) :=
  (k.smul _).mono (mul_le_mul_of_nonneg_right ((norm_state_apply_le p _).trans h.norm)
    ((norm_nonneg _).trans k.norm))

theorem atom {p : Model} {M : ℝ} (X : Fin m → Block p w M) (i : Fin m) :
    Controlled (fun j => (X j).c) w (X i).op M :=
  ⟨⟨(X i).bound,fun _ hg => (Gap.exterior (hg i) (X i).local_even).mono (X i).bound⟩,
    fun hs => evenAlg_mono (hs i) (X i).local_even⟩

end Controlled

def raw₂ (p : Model) (A B : ChainAlg) := A*B - state p (A*B) • (1:ChainAlg)

def raw₃ (p : Model) (A B C : ChainAlg) :=
  A*(B*C) - state p (A*(B*C)) • (1:ChainAlg) -
    (state p (A*B) • C + state p (B*C) • A + state p (A*C) • B)

variable {m w : ℕ} {x : Fin m → ℤ} {A B C : ChainAlg} {M : ℝ}

theorem Controlled.raw₂ (p : Model) (h : Controlled x w A M) (k : Controlled x w B M) :
    Controlled x w (Many.raw₂ p A B) (2*M^2) :=
  ((h.mul k).sub ((h.mul k).mean Controlled.one p)).mono (by ring_nf; exact le_rfl)

theorem Controlled.raw₃ (p : Model) (h : Controlled x w A M) (k : Controlled x w B M)
    (l : Controlled x w C M) : Controlled x w (Many.raw₃ p A B C) (5*M^3) := by
  have h₃ := h.mul (k.mul l)
  exact ((h₃.sub (h₃.mean Controlled.one p)).sub
    ((((h.mul k).mean l p).add ((k.mul l).mean h p)).add ((h.mul l).mean k p))).mono
      (by ring_nf; exact le_rfl)

theorem raw₂_centred (p : Model) (A B : ChainAlg) : state p (raw₂ p A B) = 0 := by
  simp [raw₂]

theorem raw₃_centred (p : Model) (ha : state p A = 0) (hb : state p B = 0)
    (hc : state p C = 0) : state p (raw₃ p A B C) = 0 := by
  simp [raw₃,ha,hb,hc]

theorem translate_raw₂ (p : Model) (A B : ChainAlg) (z : ℤ) :
    raw₂ p (translate z A) (translate z B) = translate z (raw₂ p A B) := by
  simp only [raw₂,map_sub,map_smul,map_one,← map_mul,state_translate]

theorem translate_raw₃ (p : Model) (A B C : ChainAlg) (z : ℤ) :
    raw₃ p (translate z A) (translate z B) (translate z C) = translate z (raw₃ p A B C) := by
  simp only [raw₃,map_sub,map_add,map_smul,map_one,← map_mul,state_translate]

end Hubbard.Line.Many

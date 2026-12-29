module

public import Hubbard.LineMixing

/-!
# Physical fermion seams in centred boxes

Closing the odd box adds the hopping term from n to -n. To close the even
interval [-n,n-1], the site n is first detached. The spare site carries
the identity in the Gibbs weight, which cancels in normalized traces.
All bonds below use the actual CAR generators, including the wrap bond.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock
attribute [local instance 100] LieRing.ofAssociativeRing

def oddSeam (n : ℕ) : Mat n :=
  -bond annihilator (site n n) (site n (-(n:ℤ)))

def evenSeam (p : Model) (n : ℕ) : Mat n :=
  -term n p.U p.μ p.h n +
    bond annihilator (site n ((n:ℤ)-1)) (site n n) -
    bond annihilator (site n ((n:ℤ)-1)) (site n (-(n:ℤ)))

/-- The two sites of each bond in layer j have radii j and j+1. -/
def shell (j : ℤ) : Set ℤ := {x | j ≤ (x.natAbs:ℤ) ∧ (x.natAbs:ℤ) ≤ j+1}

/-- Locality with respect to the physical CAR algebra, including odd test elements. -/
structure ShellSupported {n : ℕ} (j : ℤ) (A : Mat n) : Prop where
  mem : A ∈ supp n (shell j)
  comm : ∀ {T : Set ℤ} {X : Mat n}, Disjoint (shell j) T → X ∈ supp n T → Commute A X

structure IsSeam (p : Model) {n : ℕ} (B : Mat n) : Prop where
  self : star B = B
  le : ‖B‖ ≤ 3 * strength p.U p.μ p.h
  supported : ShellSupported ((n:ℤ)-1) B

variable {n : ℕ} {j i k : ℤ} {A B : Mat n}

theorem ShellSupported.zero (n : ℕ) (j : ℤ) : ShellSupported j (0 : Mat n) :=
  ⟨zero_mem _, fun _ _ => Commute.zero_left _⟩

theorem ShellSupported.add (ha : ShellSupported j A) (hb : ShellSupported j B) :
    ShellSupported j (A+B) :=
  ⟨add_mem ha.mem hb.mem, fun hd hx => (ha.comm hd hx).add_left (hb.comm hd hx)⟩

theorem ShellSupported.neg (ha : ShellSupported j A) : ShellSupported j (-A) :=
  ⟨neg_mem ha.mem, fun hd hx => (ha.comm hd hx).neg_left⟩

theorem ShellSupported.sub (ha : ShellSupported j A) (hb : ShellSupported j B) :
    ShellSupported j (A-B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem term_supported (p : Model) (n : ℕ) (hi : i ∈ shell j) (hi' : i+1 ∈ shell j) :
    ShellSupported j (term n p.U p.μ p.h i) :=
  ⟨term_mem _ _ _ hi hi', fun hd hx =>
    term_comm _ _ _ (Set.disjoint_left.mp hd hi) (Set.disjoint_left.mp hd hi') hx⟩

theorem bond_self {L : ℕ} (a b : Fin L) :
    star (bond annihilator a b) = bond annihilator a b := by
  simp only [bond, hop, star_add, star_mul, star_star]
  abel

theorem bond_supported (hi : i ∈ box n) (hk : k ∈ box n)
    (hi' : i ∈ shell j) (hk' : k ∈ shell j) :
    ShellSupported j (bond annihilator (site n i) (site n k)) := by
  constructor
  · have u := hop_mem hi hi' hk hk'
    have v := hop_mem hk hk' hi hi'
    exact add_mem (add_mem (u .up) (u .down)) (add_mem (v .up) (v .down))
  · intro T X hd hx
    unfold supp CARTrace.alg at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem _ hz =>
      obtain ⟨a, ha, t, rfl⟩ := hz
      have hp (x y : Fin (2*n+1)) (hx : pos x ∈ shell j) (s : Spin) :
          Commute (hop annihilator x y s) (annihilator a t) := by
        have hne : x ≠ a := fun he => Set.disjoint_left.mp hd hx (he.symm ▸ ha)
        rw [commute_iff_lie_eq, (car_chain _).hop_annihilate, ite_eq_right (fun he => hne he.1)]
      have u := hp (site n i) (site n k) (by rwa [pos_site hi])
      have v := hp (site n k) (site n i) (by rwa [pos_site hk])
      exact ((u .up).add_left (u .down)).add_left ((v .up).add_left (v .down))
    | algebraMap r => exact (Algebra.commutes r _).symm
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | star _ _ ha => simpa only [bond_self] using ha.star_star

variable (p : Model)

theorem zero_isSeam (n : ℕ) : IsSeam p (0 : Mat n) := by
  refine ⟨star_zero _, ?_, ShellSupported.zero ..⟩
  rw [norm_zero]
  exact mul_nonneg (by norm_num) (strength_nonneg ..)

theorem oddSeam_isSeam (n : ℕ) : IsSeam p (oddSeam n) := by
  constructor
  · rw [oddSeam, star_neg, bond_self]
  · rw [oddSeam, norm_neg]
    refine (norm_bond ..).trans ?_
    unfold strength
    linarith [abs_nonneg p.U, abs_nonneg p.μ, abs_nonneg p.h]
  · apply ShellSupported.neg
    apply bond_supported <;> simp only [mem_box, shell, Set.mem_ofPred_eq] <;> omega

theorem evenSeam_isSeam (hn : 0 < n) : IsSeam p (evenSeam p n) := by
  constructor
  · rw [evenSeam, star_sub, star_add, star_neg, term_self, bond_self, bond_self]
  · rw [evenSeam]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_neg]
    refine (add_le_add (add_le_add (norm_term ..) (norm_bond ..)) (norm_bond ..)).trans ?_
    unfold strength
    linarith [abs_nonneg p.U, abs_nonneg p.μ, abs_nonneg p.h]
  · have h₁ : (n:ℤ) ∈ box n := mem_box.mpr (by omega)
    have h₂ : (n:ℤ) ∈ shell ((n:ℤ)-1) := by simp only [shell, Set.mem_ofPred_eq]; omega
    have hterm : ShellSupported ((n:ℤ)-1) (term n p.U p.μ p.h n) := by
      rw [term, ite_eq_left h₁, ite_eq_right (show (n:ℤ)+1 ∉ box n by rw [mem_box]; omega),
        sub_zero]
      constructor
      · exact onsite_mem _ _ _ h₁ h₂
      · intro T X hd hx
        have he : (n:ℤ) ∉ T := Set.disjoint_left.mp hd h₂
        have ht : (n:ℤ)+1 ∉ T ∩ (box n : Set ℤ) := by
          simp only [Set.mem_inter_iff, Finset.mem_coe, mem_box]
          omega
        have hm : X ∈ supp n (T ∩ (box n : Set ℤ)) :=
          by
            have hsub : {x : Fin (2*n+1) | pos x ∈ T} ⊆
                {x | pos x ∈ T ∩ (box n : Set ℤ)} := fun x h => ⟨h, pos_mem x⟩
            exact CARTrace.alg_mono hsub hx
        have hc := term_comm (i := (n:ℤ)) (S := T ∩ (box n : Set ℤ)) p.U p.μ p.h (fun h => he h.1) ht hm
        rwa [term, ite_eq_left h₁, ite_eq_right (show (n:ℤ)+1 ∉ box n by rw [mem_box]; omega),
          sub_zero] at hc
    refine (hterm.neg.add (bond_supported ?_ h₁ ?_ h₂)).sub (bond_supported ?_ ?_ ?_ ?_)
    all_goals simp only [mem_box, shell, Set.mem_ofPred_eq]; omega

end Hubbard.Line
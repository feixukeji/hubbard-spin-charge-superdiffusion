module

public import Hubbard.AuxTile
public import Hubbard.AuxHermitian
public import Hubbard.EvenCAR

/-!
# Even physical entries of auxiliary interval matrices

All auxiliary entries are in the even local star algebra of the interval.
This is preserved by reflection and by the recursion for the first tile.
It implies `Apart` for the two factors at any interval cut.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxRebuild
open AuxSplit AuxPhysical AuxTile AuxHermitian CARTrace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def MatIn (R : StarSubalgebra ℂ A) (X : Mat A) : Prop := ∀ a b, X a b ∈ R

namespace MatIn
variable {R R' : StarSubalgebra ℂ A} {X Y : Mat A}

theorem mono (h : MatIn R X) (hle : R ≤ R') : MatIn R' X := fun i j => hle (h i j)

theorem zero : MatIn R 0 := fun _ _ => zero_mem R

theorem one : MatIn R 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one_mem R
  · exact zero_mem R

theorem add (hx : MatIn R X) (hy : MatIn R Y) : MatIn R (X + Y) :=
  fun i j => add_mem (hx i j) (hy i j)

theorem sub (hx : MatIn R X) (hy : MatIn R Y) : MatIn R (X - Y) :=
  fun i j => sub_mem (hx i j) (hy i j)

theorem smul (z : ℂ) (hx : MatIn R X) : MatIn R (z • X) :=
  fun i j => R.smul_mem (hx i j) z

theorem mul (hx : MatIn R X) (hy : MatIn R Y) : MatIn R (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun a _ => mul_mem (hx i a) (hy a j)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Mat A} (hf : ∀ x ∈ s, MatIn R (f x)) :
    MatIn R (∑ x ∈ s, f x) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_mem fun x hx => hf x hx i j

theorem convolution {f g : ℕ → Mat A} (hf : ∀ j, MatIn R (f j)) (hg : ∀ j, MatIn R (g j))
    (k : ℕ) : MatIn R (conv f g k) :=
  sum fun j _ => (hf j).mul (hg (k-j))

theorem reflected (hx : MatIn R X) : MatIn R (reflect X) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact star_mem (hx 1 1)
  · exact neg_mem (star_mem (hx 1 0))
  · exact neg_mem (star_mem (hx 0 1))
  · exact star_mem (hx 0 0)

theorem hermitian (hx : MatIn R X) : MatIn R (herm X) :=
  smul _ (hx.add hx.reflected)

private theorem scalar_mem {x : A} (hx : x ∈ R) : MatIn R (scalar x) := by
  intro i j
  change (if i = j then x else 0) ∈ R
  split
  · exact hx
  · exact zero_mem R

theorem aux_mem {P : Vec A} (hp : ∀ a, P a ∈ R) : MatIn R (aux P) := by
  change MatIn R ((1/2 : ℂ) • twiceAux P)
  apply smul
  intro i j
  fin_cases i <;> fin_cases j
  · exact neg_mem (R.smul_mem (hp 2) Complex.I)
  · exact sub_mem (neg_mem (R.smul_mem (hp 0) Complex.I)) (hp 1)
  · exact add_mem (neg_mem (R.smul_mem (hp 0) Complex.I)) (hp 1)
  · exact R.smul_mem (hp 2) Complex.I

theorem T_mem {P Q : Vec A} (hp : ∀ a, P a ∈ R) (hq : ∀ a, Q a ∈ R) (k : ℕ) :
    MatIn R (T P Q k) := by
  have p := aux_mem hp
  have q := aux_mem hq
  have hz (a) : Z Q a ∈ R := R.smul_mem
    (sub_mem (mul_mem (hq _) (hq _)) (mul_mem (hq _) (hq _))) _
  have hv (a) : V P a ∈ R := sum_mem fun b _ => R.smul_mem
    (add_mem (add_mem (mul_mem (mul_mem (hp a) (hp b)) (hp b))
      (mul_mem (mul_mem (hp b) (hp a)) (hp b))) (mul_mem (mul_mem (hp b) (hp b)) (hp a))) _
  have hd : dot P P ∈ R := sum_mem fun a _ => mul_mem (hp a) (hp a)
  have ht : MatIn R (logThree P Q) :=
    sub (sub (smul _ (aux_mem hz)) (smul _ (aux_mem hv))) (smul _ (scalar_mem hd))
  match k with
  | 0 => exact one
  | 1 => exact p
  | 2 => exact add (smul _ q) (smul _ (p.mul p))
  | 3 => exact add (ht.add (smul _ ((p.mul q).add (q.mul p)))) (smul _ ((p.mul p).mul p))
  | _ + 4 => exact zero

end MatIn

variable {L l m r : ℕ} (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

def localAlg (l r : ℕ) := evenAlg c (sites L l r : Set (Fin L))

theorem localAlg_mono {a b : ℕ} (ha : a ≤ l) (hb : r ≤ b) :
    localAlg c l r ≤ localAlg c a b := by
  apply evenAlg_mono
  intro x hx
  simp only [Finset.mem_coe, sites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

theorem bilinear_mem {x y : Fin L} (hx : x ∈ sites L l r) (hy : y ∈ sites L l r)
    (a : Fin 3) : bilinear c x y a ∈ localAlg c l r := by
  have he (s t : Spin) : Yangian.E c x s y t ∈ localAlg c l r :=
    StarAlgebra.subset_adjoin ℂ _
      ⟨_, ⟨x, hx, s, Or.inr rfl⟩, _, ⟨y, hy, t, Or.inl rfl⟩, rfl⟩
  fin_cases a
  · exact (localAlg c l r).smul_mem (add_mem (he .up .down) (he .down .up)) (1/2 : ℂ)
  · exact (localAlg c l r).smul_mem (sub_mem (he .up .down) (he .down .up)) (-Complex.I/2)
  · exact (localAlg c l r).smul_mem (sub_mem (he .up .up) (he .down .down)) (1/2 : ℂ)

theorem intervalT_mem (l r k : ℕ) : MatIn (localAlg c l r) (intervalT c U B l r k) := by
  have hs {x} (hx : x ∈ sites L l r) (a) : S c x a ∈ localAlg c l r := bilinear_mem c hx hx a
  apply MatIn.T_mem
  · intro a
    rw [M, Finset.sum_apply]
    exact sum_mem fun _ hx => hs hx a
  · intro a
    simp only [Y, Pi.add_apply, Finset.sum_apply]
    apply add_mem
    · refine sum_mem fun x hx => sum_mem fun y hy => ?_
      split
      · exact sub_mem (mul_mem (hs hx _) (hs hy _)) (mul_mem (hs hx _) (hs hy _))
      · exact zero_mem _
    · refine sum_mem fun e he => ?_
      have h : e.1 ∈ sites L l r ∧ e.2 ∈ sites L l r := by
        simp only [sites, bonds, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        omega
      exact (localAlg c l r).smul_mem ((localAlg c l r).smul_mem
        (sub_mem (bilinear_mem c h.1 h.2 a) (bilinear_mem c h.2 h.1 a)) (-Complex.I)) (U : ℂ)⁻¹

theorem W_mem (l r k : ℕ) : MatIn (localAlg c l r) (W c U B l r k) := by
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases hl : l < r
    · rw [W_eq c U B hl]
      refine (intervalT_mem c U B l r k).sub (MatIn.sum fun m hm => ?_)
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioo.mp hm
      exact MatIn.convolution (fun j => (ih m hm₂ j).mono (localAlg_mono c le_rfl hm₂.le))
        (fun j => (intervalT_mem c U B m r j).mono (localAlg_mono c hm₁.le le_rfl)) k
    · rw [W_empty c U B (le_of_not_gt hl)]
      exact MatIn.zero

/-- Truncate each tile before rebuilding, keeping the physical Hermitian
part in each auxiliary basis direction. -/
def W' (l r k : ℕ) : Mat A := if k ≤ 3 then herm (W c U B l r k) else 0

theorem W'_mem (l r k : ℕ) : MatIn (localAlg c l r) (W' c U B l r k) := by
  unfold W'
  split
  · exact (W_mem c U B l r k).hermitian
  · exact MatIn.zero

variable {c}

theorem apart_of_mem (hc : CAR c) {X Y : Mat A}
    (hx : MatIn (localAlg c l m) X) (hy : MatIn (localAlg c m r) Y) : Apart X Y := by
  have hd : Disjoint (sites L l m : Set (Fin L)) (sites L m r : Set (Fin L)) := by
    refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (Finset.mem_filter.mp h₁).2.2.not_ge (Finset.mem_filter.mp h₂).2.1
  exact fun i j a b => even_comm hc hd (hx i j) (evenAlg_le (hy a b))

end Hubbard.AuxRebuild

module

public import Hubbard.YangianInteraction
public import Hubbard.Chain

/-!
# Equation (dj) and the free boundary terms

For a single nearest-neighbour bond the hopping contribution is a
difference of K terms. On an open chain all terms mixing different
bonds cancel in pairs. The diagonal contributions telescope.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {c : ι → Spin → A} {x y : ι} {I : Finset ι}

def symT (c : ι → Spin → A) (x y : ι) := T3 c x y + T3 c y x

@[simp] lemma symT_self (c : ι → Spin → A) (x : ι) :
    symT c x x = (2:ℂ) • spinZ c x := by rw [symT, T3_diag, two_smul]

lemma symT_comm (c : ι → Spin → A) (x y : ι) : symT c x y = symT c y x := add_comm _ _

def hopping [DecidableEq ι] (c : ι → Spin → A) (a b x y : ι) :=
  (if b = y then symT c x a else 0) + (if a = y then symT c x b else 0) -
  ((if b = x then symT c a y else 0) + (if a = x then symT c b y else 0))

set_option maxHeartbeats 800000 in
theorem bond_dj [DecidableEq ι] (h : CAR c) (a b x y : ι) :
    Complex.I • ⁅-bond c a b, spinCurrent c x y⁆ = hopping c a b x y := by
  rw [spinCurrent, lie_sub, smul_sub, i_flux, i_flux]
  simp only [bond, neg_lie, add_lie, h.hop_hop, hopping, symT, T3,
    and_true, and_false, ite_false, reduceCtorEq]
  split_ifs <;> module

theorem dj [DecidableEq ι] (h : CAR c) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y)
    (bonds : Finset (ι × ι)) (U μ f : ℝ) :
    Complex.I • ⁅hamiltonian c I bonds U μ f, spinCurrent c x y⁆ =
      (∑ e ∈ bonds, hopping c e.1 e.2 x y) - (U:ℂ) • A3 c x y := by
  have h₀ := sum_density_current h hx hy .charge
  have h₁ := sum_density_current h hx hy .spin
  simp only [density] at h₀ h₁
  rw [hamiltonian, sub_lie, sub_lie, add_lie, smul_lie, smul_lie, smul_lie, h₀, h₁,
    smul_zero, smul_zero, sub_zero, sub_zero, smul_add, smul_comm Complex.I (U:ℂ),
    interaction_dj h hx hy hxy, smul_neg, ← sub_eq_add_neg, ← Finset.sum_neg_distrib,
    sum_lie, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => bond_dj h _ _ _ _

theorem hopping_neighbours [DecidableEq ι] (c : ι → Spin → A)
    {a x y b : ι} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (hxb : x ≠ b) (hyb : y ≠ b) :
    hopping c a x x y + hopping c x y x y + hopping c y b x y =
      K3 c x y b - K3 c a x y := by
  simp only [hopping, hax, hay, hxy, hxy.symm, hxb.symm, hyb.symm, ite_false, ite_true,
    symT_self]
  unfold K3 symT
  abel

theorem dj_local [DecidableEq ι] (h : CAR c) {a b : ι}
    (hx : x ∈ I) (hy : y ∈ I)
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) (hxb : x ≠ b) (hyb : y ≠ b)
    (U μ f : ℝ) :
    Complex.I • ⁅hamiltonian c I {(a,x),(x,y),(y,b)} U μ f, spinCurrent c x y⁆ =
      K3 c x y b - K3 c a x y - (U:ℂ) • A3 c x y := by
  rw [dj h hx hy hxy]
  rw [Finset.sum_insert (by simp [hax, hay]), Finset.sum_insert (by simp [hxy]),
    Finset.sum_singleton, ← add_assoc, hopping_neighbours c hax hay hxy hxb hyb]

variable {L : ℕ}

lemma openBond_left_eq {e f : Fin L × Fin L} (he : e ∈ Chain.openBonds L)
    (hf : f ∈ Chain.openBonds L) : e.1 = f.1 ↔ e = f := by
  have h := (Finset.mem_filter.mp he).2
  have h' := (Finset.mem_filter.mp hf).2
  exact ⟨fun hh => Prod.ext hh (Fin.ext (by omega)), fun hh => hh ▸ rfl⟩

lemma openBond_right_eq {e f : Fin L × Fin L} (he : e ∈ Chain.openBonds L)
    (hf : f ∈ Chain.openBonds L) : e.2 = f.2 ↔ e = f := by
  have h := (Finset.mem_filter.mp he).2
  have h' := (Finset.mem_filter.mp hf).2
  exact ⟨fun hh => Prod.ext (Fin.ext (by omega)) hh, fun hh => hh ▸ rfl⟩

theorem hopping_pair (c : Fin L → Spin → A) {e f : Fin L × Fin L}
    (he : e ∈ Chain.openBonds L) (hf : f ∈ Chain.openBonds L) :
    hopping c f.1 f.2 e.1 e.2 + hopping c e.1 e.2 f.1 f.2 =
      if f = e then (4:ℂ) • (spinZ c e.1 - spinZ c e.2) else 0 := by
  by_cases h : f = e
  · subst f
    have h₁ := (Finset.mem_filter.mp he).2
    have hn : e.1 ≠ e.2 := by omega
    simp only [hopping, hn, hn.symm, ite_false, ite_true, symT_self]
    module
  · simp only [hopping, openBond_left_eq he hf, openBond_right_eq he hf,
      openBond_left_eq hf he, openBond_right_eq hf he, ite_eq_right h,
      ite_eq_right (Ne.symm h), eq_comm (a := f.2) (b := e.1),
      eq_comm (a := f.1) (b := e.2)]
    abel

/-- Discrete telescoping for open bonds, including the single-site interval. -/
theorem telescope_open {B : Type*} [AddCommGroup B] (v : Fin (L+1) → B) :
    (∑ e ∈ Chain.openBonds (L+1), (v e.1 - v e.2)) = v 0 - v (Fin.last L) := by
  have h₁ : (∑ e ∈ Chain.openBonds (L+1), v e.1) =
      ∑ x ∈ Finset.univ.erase (Fin.last L), v x := by
    refine Finset.sum_bij (fun e _ => e.1) ?_
      (fun _ he _ hf hij => (openBond_left_eq he hf).mp hij) ?_ (fun _ _ => rfl)
    · intro e he
      have hh := (Finset.mem_filter.mp he).2
      exact Finset.mem_erase.mpr ⟨by rw [Ne, Fin.ext_iff, Fin.val_last]; omega, Finset.mem_univ _⟩
    · intro x hx
      have hh := (Finset.mem_erase.mp hx).1
      rw [Ne, Fin.ext_iff, Fin.val_last] at hh
      exact ⟨(x,⟨x.val+1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have h₂ : (∑ e ∈ Chain.openBonds (L+1), v e.2) =
      ∑ x ∈ Finset.univ.erase 0, v x := by
    refine Finset.sum_bij (fun e _ => e.2) ?_
      (fun _ he _ hf hij => (openBond_right_eq he hf).mp hij) ?_ (fun _ _ => rfl)
    · intro e he
      have hh := (Finset.mem_filter.mp he).2
      exact Finset.mem_erase.mpr ⟨by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega, Finset.mem_univ _⟩
    · intro x hx
      have hh := (Finset.mem_erase.mp hx).1
      rw [Ne, Fin.ext_iff, Fin.val_zero] at hh
      exact ⟨(⟨x.val-1, by omega⟩,x), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  rw [Finset.sum_sub_distrib, h₁, h₂, eq_sub_of_add_eq (Finset.sum_erase_add _ v
    (Finset.mem_univ (Fin.last L))), eq_sub_of_add_eq (Finset.sum_erase_add _ v
    (Finset.mem_univ (0:Fin (L+1))))]
  abel

theorem hopping_total (c : Fin (L+1) → Spin → A) :
    (∑ e ∈ Chain.openBonds (L+1), ∑ f ∈ Chain.openBonds (L+1),
      hopping c f.1 f.2 e.1 e.2) = (2:ℂ) • (spinZ c 0 - spinZ c (Fin.last L)) := by
  let B := Chain.openBonds (L+1)
  let g (e f : Fin (L+1) × Fin (L+1)) := hopping c f.1 f.2 e.1 e.2
  have he (e) (he : e ∈ B) :
      ∑ f ∈ B, (g e f + g f e) = (4:ℂ) • (spinZ c e.1 - spinZ c e.2) := by
    rw [Finset.sum_congr rfl (fun f hf => hopping_pair c he hf), Finset.sum_ite_eq',
      ite_eq_left he]
  have ht := Finset.sum_congr (s₂ := B) rfl he
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum] at ht
  rw [Finset.sum_comm (f := fun e f => g f e), show B = Chain.openBonds (L+1) from rfl,
    telescope_open (spinZ c)] at ht
  have hh := congrArg (fun v => (1/2:ℂ) • v) ht
  simp only [← two_smul ℂ, smul_smul, show (1/2:ℂ)*2 = 1 by norm_num,
    show (1/2:ℂ)*4 = 2 by norm_num, one_smul] at hh
  exact hh

/-- The only free contribution to the derivative of the open current
is an endpoint difference. -/
theorem dj_open {c : Fin (L+1) → Spin → A} (h : CAR c) (U μ f : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ (Chain.openBonds (L+1)) U μ f,
      ∑ e ∈ Chain.openBonds (L+1), spinCurrent c e.1 e.2⁆ =
      (2:ℂ) • (spinZ c 0 - spinZ c (Fin.last L)) -
      (U:ℂ) • (∑ e ∈ Chain.openBonds (L+1), A3 c e.1 e.2) := by
  rw [lie_sum, Finset.smul_sum]
  have hn (e) (he : e ∈ Chain.openBonds (L+1)) : e.1 ≠ e.2 := by
    have := (Finset.mem_filter.mp he).2
    omega
  rw [Finset.sum_congr rfl (fun e he => dj h (Finset.mem_univ _) (Finset.mem_univ _)
    (hn e he) _ U μ f), Finset.sum_sub_distrib, ← Finset.smul_sum, hopping_total]

end Hubbard.Yangian

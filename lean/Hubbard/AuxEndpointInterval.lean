module

public import Hubbard.AuxRebuild

/-!
# The open-chain identities on a translated interval

Relabel the sites of `[l,l+n)` by `Fin n`. The embedding preserves the
strict order in the spin-pair sum and carries the open bonds exactly onto
the internal bonds, with their orientations.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxEndpoint
open AuxSplit AuxPhysical AuxTile AuxEnds

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {L l n r : ℕ} (c : Fin L → Spin → A)

def ham (U μ : ℝ) (l r : ℕ) : A :=
  hamiltonian c (sites L l r) (bonds L (Finset.range L) l r) U μ 0

/-- Natural-number coordinates for the endpoint formulas, extended by zero. -/
def spinAt (i : ℕ) : Vec A := if h : i < L then S c ⟨i,h⟩ else 0

def currentAt (i : ℕ) : Vec A :=
  if h : i+1 < L then j c ⟨i,by omega⟩ ⟨i+1,h⟩ else 0

theorem spinAt_val (x : Fin L) : spinAt c x.val = S c x := by
  simp [spinAt, x.isLt]

theorem currentAt_val (x y : Fin L) (h : x.val + 1 = y.val) : currentAt c x.val = j c x y := by
  have hy : x.val + 1 < L := h.trans_lt y.isLt
  rw [currentAt, dite_eq_left hy]
  exact congrArg (j c x) (Fin.ext h)

def shift (h : l+n ≤ L) : Fin n ↪ Fin L where
  toFun i := ⟨l+i.val, by omega⟩
  inj' := by intro i j he; simp [Fin.ext_iff] at he; exact Fin.ext he

theorem shift_val (h : l+n ≤ L) (i : Fin n) : (shift h i).val = l+i.val := rfl

def slice (h : l+n ≤ L) (i : Fin n) := c (shift h i)

private theorem sum_sites {V : Type*} [AddCommMonoid V] (h : l+n ≤ L) (f : Fin L → V) :
    ∑ x ∈ sites L l (l+n), f x = ∑ i : Fin n, f (shift h i) := by
  symm
  refine Finset.sum_bij (fun i _ => shift h i) ?_
    (fun _ _ _ _ he => (shift h).injective he) ?_ (fun _ _ => rfl)
  · intro i _
    simp only [sites, Finset.mem_filter, Finset.mem_univ, shift_val]
    exact ⟨trivial, by omega⟩
  · intro x hx
    have := (Finset.mem_filter.mp hx).2
    refine ⟨⟨x.val-l, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    rw [shift_val]
    dsimp
    omega

private theorem sum_bonds {V : Type*} [AddCommMonoid V] (h : l+n ≤ L)
    (f : Fin L → Fin L → V) :
    (∑ e ∈ bonds L (Finset.range L) l (l+n), f e.1 e.2) =
      ∑ e ∈ Chain.openBonds n, f (shift h e.1) (shift h e.2) := by
  symm
  refine Finset.sum_bij (fun e _ => (shift h e.1, shift h e.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    have he' : e.1.val + 1 = e.2.val := (Finset.mem_filter.mp he).2
    simp only [bonds, Finset.mem_filter, Finset.mem_univ, true_and, shift_val, Finset.mem_range]
    omega
  · intro e _ d _ he
    exact Prod.ext ((shift h).injective (congrArg Prod.fst he))
      ((shift h).injective (congrArg Prod.snd he))
  · intro e he
    simp only [bonds, Finset.mem_filter, Finset.mem_range] at he
    let x : Fin n := ⟨e.1.val-l, by omega⟩
    let y : Fin n := ⟨e.2.val-l, by omega⟩
    refine ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp [x,y]; omega
    · apply Prod.ext <;> apply Fin.ext <;> simp only [shift_val, x, y] <;> omega

theorem ham_slice (U μ : ℝ) (h : l+(n+1) ≤ L) :
    ham c U μ l (l+(n+1)) = H (slice c h) U μ := by
  unfold ham H hamiltonian
  rw [sum_bonds h (bond c), sum_sites h (interaction c), sum_sites h (charge c),
    sum_sites h (spinZ c)]
  rfl

theorem total_slice (h : l+(n+1) ≤ L) :
    total (slice c h) = M c (sites L l (l+(n+1))) := by
  rw [total, M, M, sum_sites h]
  rfl

theorem T_slice (U : ℝ) (h : l+(n+1) ≤ L) :
    intervalT c U (Finset.range L) l (l+(n+1)) = openT (slice c h) U := by
  rw [intervalT, openT, total_slice]
  congr 1
  have ho (i j : Fin (n+1)) : shift h i < shift h j ↔ i < j := by
    simp only [Fin.lt_def, shift_val, Nat.add_lt_add_iff_left]
  unfold openY Y
  rw [sum_bonds h (fun x y => (U : ℂ)⁻¹ • j c x y)]
  simp_rw [sum_sites h, ho]
  rfl

theorem total_left (hl : l < r) (hr : r ≤ L) :
    M c (sites L l r) - spinAt c l = M c (sites L (l+1) r) := by
  let x : Fin L := ⟨l, by omega⟩
  have he : sites L l r = insert x (sites L (l+1) r) := by
    ext i
    simp only [sites, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff, x]
    omega
  have hx : x ∉ sites L (l+1) r := by simp [sites, x]
  have hs : spinAt c l = S c x := spinAt_val c x
  rw [M, he, Finset.sum_insert hx, hs, add_sub_cancel_left]
  rfl

theorem total_right (hl : l < r) (hr : r ≤ L) :
    M c (sites L l r) - spinAt c (r-1) = M c (sites L l (r-1)) := by
  let x : Fin L := ⟨r-1, by omega⟩
  have he : sites L l r = insert x (sites L l (r-1)) := by
    ext i
    simp only [sites, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff, x]
    omega
  have hx : x ∉ sites L l (r-1) := by simp [sites, x]
  have hs : spinAt c (r-1) = S c x := spinAt_val c x
  rw [M, he, Finset.sum_insert hx, hs, add_sub_cancel_left]
  rfl

def contactL (i : ℕ) := epsComm (spinAt c i) (currentAt c i)
def contactR (i : ℕ) := epsComm (spinAt c (i+1)) (currentAt c i)

/-- On a single site both bond terms vanish. On two sites both terms refer
to the same bond and use different endpoint spins. -/
theorem contacts_slice (h : l+(n+1) ≤ L) :
    contacts (slice c h) =
      if l+2 ≤ l+(n+1) then contactL c l - contactR c (l+(n+1)-2) else 0 := by
  cases n with
  | zero =>
    have hem : Chain.openBonds 1 = ∅ := by
      ext e
      simp [Chain.openBonds]
    simp [contacts, hem]
  | succ n =>
    let a : Fin (n+2) × Fin (n+2) := (0, ⟨1, by omega⟩)
    let b : Fin (n+2) × Fin (n+2) := (⟨n, by omega⟩, Fin.last (n+1))
    have ha : a ∈ Chain.openBonds (n+2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hb : b ∈ Chain.openBonds (n+2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have first (f : Fin (n+2) × Fin (n+2) → Vec A) :
        (∑ e ∈ Chain.openBonds (n+2), if e.1 = 0 then f e else 0) = f a := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · exact ite_eq_left rfl
      · exact fun e he hn => ite_eq_right fun heq => hn ((Yangian.openBond_left_eq he ha).mp heq)
    have last (f : Fin (n+2) × Fin (n+2) → Vec A) :
        (∑ e ∈ Chain.openBonds (n+2), if e.2 = Fin.last (n+1) then f e else 0) = f b := by
      rw [Finset.sum_eq_single_of_mem b hb]
      · exact ite_eq_left rfl
      · exact fun e he hn => ite_eq_right fun heq => hn ((Yangian.openBond_right_eq he hb).mp heq)
    have hl : spinAt c l = S (slice c h) 0 := spinAt_val c (shift h a.1)
    have hr : spinAt c (l+n+1) = S (slice c h) (Fin.last (n+1)) := spinAt_val c (shift h b.2)
    have hjl : currentAt c l = j (slice c h) a.1 a.2 :=
      currentAt_val c (shift h a.1) (shift h a.2) rfl
    have hjr : currentAt c (l+n) = j (slice c h) b.1 b.2 :=
      currentAt_val c (shift h b.1) (shift h b.2) rfl
    rw [contacts, Finset.sum_sub_distrib, first, last, ite_eq_left (by omega),
      show l + (n+1+1) - 2 = l+n by omega, contactL, contactR, hl, hr, hjl, hjr]

end Hubbard.AuxEndpoint

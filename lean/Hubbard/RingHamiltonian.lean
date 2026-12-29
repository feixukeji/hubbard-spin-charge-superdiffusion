module

public import Hubbard.LineSeam

/-!
# The ring Hamiltonian and its representation inside a centred box

The physical ring uses exactly the CAR generators indexed by Fin L. For
odd L this is the centred box. For even L we compare normalized traces
through the inclusion of the first L generators into the L+1-site box.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

def ringH (p : Model) (L : ℕ) : Chain.Space L :=
  hamiltonian annihilator Finset.univ (Chain.ringBonds L) p.U p.μ p.h

variable {L n : ℕ}

def addSite (L : ℕ) : Fin L ↪ Fin (L+1) where
  toFun := Fin.castSucc
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (L+1) => i.val) h)

/-- The same CAR polynomial on the physical even ring and in its ambient box. -/
abbrev EvenMatches (X : Chain.Space (2*n)) (Y : Mat n) :=
  Matches annihilator (fun i => annihilator (addSite (2*n) i)) Set.univ X Y

theorem ring_eq_open_bond {a b : Fin L} (ha : a.val+1 = L) (hb : b.val = 0)
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (c : Fin L → Spin → A) (p : Model) :
    hamiltonian c Finset.univ (Chain.ringBonds L) p.U p.μ p.h =
      hamiltonian c Finset.univ (Chain.openBonds L) p.U p.μ p.h - bond c a b := by
  have he : Chain.ringBonds L = insert (a,b) (Chain.openBonds L) := by
    ext ⟨i,j⟩
    simp only [Chain.ringBonds, Chain.openBonds, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff]
    omega
  have hn : (a,b) ∉ Chain.openBonds L := by
    simp only [Chain.openBonds, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [he, hamiltonian, hamiltonian, Finset.sum_insert hn]
  abel

theorem site_left_val (n : ℕ) : (site n (-(n:ℤ))).val = 0 := by
  have h := pos_site (n := n) (i := -(n:ℤ)) (mem_box.mpr (by omega))
  unfold pos at h
  omega

theorem site_right_val (n : ℕ) : (site n n).val = 2*n := by
  have h := pos_site (n := n) (i := (n:ℤ)) (mem_box.mpr (by omega))
  unfold pos at h
  omega

theorem site_penult_val (hn : 0 < n) : (site n ((n:ℤ)-1)).val+1 = 2*n := by
  have h := pos_site (n := n) (i := (n:ℤ)-1) (mem_box.mpr (by omega))
  unfold pos at h
  omega

theorem site_right_last (n : ℕ) : site n n = Fin.last (2*n) :=
  Fin.ext (site_right_val n)

theorem ringH_odd (p : Model) (n : ℕ) : ringH p (2*n+1) = H p n (box n) + oddSeam n := by
  rw [ringH, H_full, oddSeam, ← sub_eq_add_neg]
  exact ring_eq_open_bond (congrArg Nat.succ (site_right_val n)) (site_left_val n)
    annihilator p

def addBond (e : Fin L × Fin L) : Fin (L+1) × Fin (L+1) := (e.1.castSucc, e.2.castSucc)

theorem addBond_injective (L : ℕ) : Function.Injective (addBond (L := L)) :=
  fun _ _ h => Prod.ext ((addSite L).injective (congrArg Prod.fst h))
    ((addSite L).injective (congrArg Prod.snd h))

theorem openBonds_succ {a b : Fin (L+1)} (ha : a.val+1 = L) (hb : b.val = L) :
    Chain.openBonds (L+1) = insert (a,b) ((Chain.openBonds L).image addBond) := by
  ext e
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro he
    have h := (Finset.mem_filter.mp he).2
    by_cases hj : e.2.val = L
    · exact Or.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (hj.trans hb.symm)))
    · refine Or.inr ⟨(⟨e.1.val, by omega⟩,⟨e.2.val, by omega⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · rintro (rfl | ⟨w,hw,rfl⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans hb.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

theorem sum_openBonds_succ {a b : Fin (L+1)} (ha : a.val+1 = L) (hb : b.val = L)
    (f : Fin (L+1) → Fin (L+1) → Chain.Space (L+1)) :
    (∑ e ∈ Chain.openBonds (L+1), f e.1 e.2) =
      f a b + (∑ e ∈ Chain.openBonds L, f e.1.castSucc e.2.castSucc) := by
  have hn : (a,b) ∉ (Chain.openBonds L).image addBond := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    have he' : e.2.val = b.val := congrArg (fun z => z.2.val) he
    omega
  rw [openBonds_succ ha hb, Finset.sum_insert hn, Finset.sum_image (addBond_injective L).injOn]
  rfl

theorem term_right (p : Model) (n : ℕ) :
    term n p.U p.μ p.h n = onsite n p.U p.μ p.h n := by
  rw [term, ite_eq_left (show (n:ℤ) ∈ box n by rw [mem_box]; omega),
    ite_eq_right (show (n:ℤ)+1 ∉ box n by rw [mem_box]; omega), sub_zero]

def evenGen (n : ℕ) (x : Fin (2*n)) := annihilator (addSite (2*n) x)

theorem open_succ (p : Model) (hn : 0 < n) :
    H p n (box n) =
      hamiltonian (evenGen n) Finset.univ (Chain.openBonds (2*n)) p.U p.μ p.h +
      term n p.U p.μ p.h n - bond annihilator (site n ((n:ℤ)-1)) (site n n) := by
  rw [H_full, Chain.H, hamiltonian, hamiltonian, term_right, onsite,
    sum_openBonds_succ (site_penult_val hn) (site_right_val n),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (charge annihilator),
    Fin.sum_univ_castSucc (spinZ annihilator), site_right_last]
  have he (a b : Fin (2*n)) : bond (evenGen n) a b =
      bond annihilator a.castSucc b.castSucc := rfl
  have hi (a : Fin (2*n)) : interaction (evenGen n) a = interaction annihilator a.castSucc := rfl
  have hq (a : Fin (2*n)) : charge (evenGen n) a = charge annihilator a.castSucc := rfl
  have hs (a : Fin (2*n)) : spinZ (evenGen n) a = spinZ annihilator a.castSucc := rfl
  simp only [smul_add, he, hi, hq, hs]
  abel

theorem evenSeam_eq_ringH (p : Model) (hn : 0 < n) :
    H p n (box n) + evenSeam p n =
      hamiltonian (evenGen n) Finset.univ (Chain.ringBonds (2*n)) p.U p.μ p.h := by
  let a : Fin (2*n) := ⟨2*n-1, by omega⟩
  let b : Fin (2*n) := ⟨0, by omega⟩
  have ha : a.val+1 = 2*n := by unfold a; dsimp; omega
  have hb : b.val = 0 := rfl
  have ha' : addSite (2*n) a = site n ((n:ℤ)-1) := Fin.ext
    (show a.val = _ from Nat.succ.inj (ha.trans (site_penult_val hn).symm))
  have hb' : addSite (2*n) b = site n (-(n:ℤ)) := Fin.ext (hb.trans (site_left_val n).symm)
  have he : bond (evenGen n) a b =
      bond annihilator (site n ((n:ℤ)-1)) (site n (-(n:ℤ))) := by
    rw [← ha', ← hb']
    rfl
  rw [ring_eq_open_bond ha hb, he, open_succ p hn, evenSeam]
  abel

theorem evenMatch_gen (a : Fin (2*n)) (s : Spin) :
    EvenMatches (annihilator a s) (evenGen n a s) := Matches.gen (Set.mem_univ _) s

theorem evenMatch_hop (a b : Fin (2*n)) (s : Spin) :
    EvenMatches (hop annihilator a b s) (hop (evenGen n) a b s) :=
  (evenMatch_gen a s).star.mul (evenMatch_gen b s)

theorem evenMatch_hamiltonian (p : Model) (E : Finset (Fin (2*n) × Fin (2*n))) :
    EvenMatches (hamiltonian annihilator Finset.univ E p.U p.μ p.h)
      (hamiltonian (evenGen n) Finset.univ E p.U p.μ p.h) := by
  rw [hamiltonian, hamiltonian]
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum ?_) _)
  · rintro ⟨a,b⟩ _
    exact ((evenMatch_hop a b .up).add (evenMatch_hop a b .down)).add
      ((evenMatch_hop b a .up).add (evenMatch_hop b a .down))
  · intro a _
    have h (s : Spin) := (evenMatch_hop a a s).sub (Matches.one.smul (1/2))
    exact (h .up).mul (h .down)
  · intro a _
    exact (((evenMatch_hop a a .up).add (evenMatch_hop a a .down)).sub Matches.one).smul _
  · intro a _
    exact ((evenMatch_hop a a .up).sub (evenMatch_hop a a .down)).smul _

theorem ringH_even (p : Model) (hn : 0 < n) :
    EvenMatches (ringH p (2*n)) (H p n (box n) + evenSeam p n) := by
  rw [evenSeam_eq_ringH p hn, ringH]
  exact evenMatch_hamiltonian p _

end Hubbard.Line
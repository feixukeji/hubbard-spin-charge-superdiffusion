module

public import Hubbard.RingPlaceWeight
public import Hubbard.RingAssignment

/-! # Scalar block weights after the spatial sums -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMixed RingMarked
variable {k n P : ℕ} [NeZero n] (p : Model) (row : Fin k → ℕ)
  (A : Fin k → Chain.Space (2*n))

def pairWeight (c : Bool) (i j : Fin k) :=
  ∑ u : Fin (2*n), if row i = row j → 0 < coord u then
    observe p c (A i * ringShift u (A j)) else 0

def weight (c : Bool) (s : Finset (Fin k)) : ℂ :=
  if h : s.Nonempty then
    let i := s.min' h
    let j := s.max' h
    if i = j then observe p c (A i) else pairWeight p row A c i j
  else 0

theorem weight_singleton (c : Bool) (i : Fin k) :
    weight p row A c {i} = observe p c (A i) := by simp [weight]

theorem weight_pair (c : Bool) {i j : Fin k} (hij : i < j) :
    weight p row A c {i,j} = pairWeight p row A c i j := by
  have hs : ({i,j} : Finset (Fin k)).Nonempty := ⟨i,by simp⟩
  have hm : ({i,j} : Finset (Fin k)).min' hs = i := by
    apply le_antisymm (min'_le _ _ (by simp))
    have h := min'_mem _ hs
    rw [mem_insert,mem_singleton] at h
    exact h.elim (fun e => e.ge) (fun e => hij.le.trans e.ge)
  have hM : ({i,j} : Finset (Fin k)).max' hs = j := by
    apply le_antisymm _ (le_max' _ _ (by simp))
    have h := max'_mem _ hs
    rw [mem_insert,mem_singleton] at h
    exact h.elim (fun e => e.le.trans hij.le) (fun e => e.le)
  simp only [weight,dite_eq_left hs,hm,hM,ite_eq_right hij.ne]

theorem different_rows (c : Bool) {i j : Fin k} (hr : row i ≠ row j) :
    pairWeight p row A c i j = ∑ u, observe p c (A i * ringShift u (A j)) := by
  simp [pairWeight,hr]

theorem same_row (c : Bool) {i j : Fin k} (hr : row i = row j) :
    pairWeight p row A c i j =
      ∑ u ∈ Ico 1 n, observe p c (A i * ringShift (u:Fin (2*n)) (A j)) := by
  rw [pairWeight,← RingWindow.sum_cast]
  have h (x : ℤ) (hx : x ∈ RingWindow.offsets n) :
      (row i = row j → 0 < coord (x:Fin (2*n))) ↔ 0 < x := by rw [coord_cast hx]; simp [hr]
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u:ℤ)) ?_ (fun u _ v _ he => Int.ofNat_inj.mp he) ?_ ?_
  · intro u hu
    rw [mem_Ico] at hu
    have hx : (u:ℤ) ∈ RingWindow.offsets n := RingWindow.mem_offsets.mpr (by omega)
    exact mem_filter.mpr ⟨hx,(h u hx).mpr (by omega)⟩
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have := (h x hx).mp hh
    rw [RingWindow.mem_offsets] at hx
    exact ⟨x.toNat,mem_Ico.mpr (by omega),by omega⟩
  · intro u _
    rw [Int.cast_natCast]

variable {g : Fin k → Fin P} {q : Fin k → ℕ}

theorem repeated_pair {i j : Fin k} {b : Fin P} (hij : i < j) (hb : group g b = {i,j}) :
    Repeated row g b ↔ row i = row j := by
  constructor
  · rintro ⟨u,v,huv,hr,hu,hv⟩
    rw [← mem_group,hb,mem_insert,mem_singleton] at hu hv
    have hui : u = i := by omega
    have hvj : v = j := by omega
    rwa [hui,hvj] at hr
  · intro h
    exact ⟨i,j,hij,h,mem_group.mp (by rw [hb]; simp),mem_group.mp (by rw [hb]; simp)⟩

theorem mass_eq (hq : ∀ i, 0 < q i) (hg : g ∈ RingAssignment.good q P)
    (tag : Fin P → Bool) (b : Fin P) :
    mass row g (kernel p g A tag) b = weight p row A (tag b) (group g b) := by
  classical
  rcases alternatives (g := g) hq (RingAssignment.mem_good.mp hg) b with
    ⟨i,hi,_⟩|⟨i,j,hij,hb,_,_⟩
  · have hr : ¬ Repeated row g b := by
      rintro ⟨u,v,h,_,hu,hv⟩
      rw [← mem_group,hi,mem_singleton] at hu hv
      exact h.ne (hu.trans hv.symm)
    rw [hi,weight_singleton,mass]
    simp [hr,singleton_kernel p A tag hi]
  · rw [hb,weight_pair p row A _ hij,mass,pairWeight]
    refine sum_congr rfl fun u _ => ?_
    simp only [repeated_pair row hij hb,pair_kernel p A tag hij hb]

def tags (P : ℕ) (b : Bool) : Finset (Option (Fin P)) :=
  if b then univ.image some else {none}

def flag (a : Option (Fin P)) (b : Fin P) := decide (a = some b)

def evaluate (b : Bool) (F : Bool → Finset (Fin k) → ℂ) (g : Fin k → Fin P) :=
  ∑ a ∈ tags P b, ∏ j, F (flag a j) (group g j)

theorem evaluate_false (F : Bool → Finset (Fin k) → ℂ) (g : Fin k → Fin P) :
    evaluate false F g = ∏ j, F false (group g j) := by simp [evaluate,tags,flag]

theorem evaluate_true (F : Bool → Finset (Fin k) → ℂ) (g : Fin k → Fin P) :
    evaluate true F g =
      ∑ a, F true (group g a) * ∏ j ∈ univ.erase a, F false (group g j) := by
  rw [evaluate,tags,ite_eq_left rfl,sum_image (fun _ _ _ _ h => Option.some.inj h)]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ a)]
  simp only [flag,decide_true]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [Ne.symm (mem_erase.mp hj).1]

def atPositions (f : Fin k → Fin (2*n)) (b : Bool) (s : Finset (Fin k)) :=
  observe p b (Cumulant.word (placed A f) s)

theorem evaluate_main (b : Bool) (hq : ∀ i, 0 < q i) (hd : ∑ i, q i = 2 * P)
    (f : Fin k → Fin (2*n)) :
    (P.factorial:ℂ) * mainTerm p b A q f =
      ∑ g ∈ RingAssignment.good q P, evaluate b (atPositions p A f) g := by
  cases b
  · simp only [mainTerm,Bool.false_eq_true,ite_false,evaluate_false]
    simpa only [atPositions,observe,insertCurrent,Bool.false_eq_true,ite_false,one_mul,group,
      RingAssignment.fiber] using RingAssignment.factorial_leading (ringExpect p) (placed A f) q hq hd
  · simp only [mainTerm,ite_true,evaluate_true]
    simpa only [atPositions,observe,insertCurrent,Bool.false_eq_true,ite_true,ite_false,one_mul,group,
      RingAssignment.fiber] using
        RingAssignment.factorial_leadingCurrent (ringExpect p) (placed A f) q hq hd
          (RingWindow.total .spin n)

end Hubbard.Line.RingPlace

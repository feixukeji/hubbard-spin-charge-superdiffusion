module

public import Hubbard.LineCurrent
public import Hubbard.LineMean

/-!
# Open chains of every length

Embed the physical L-site chain at positions 1,…,L of the centred box of
radius L. Keeping anchors 1,…,L preserves the last on-site term and
introduces no extra bond. Unused degrees of freedom cancel in Gibbs
expectations by CAR trace uniqueness.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) (q : Channel) {L : ℕ}

/-- The extensive charge or spin in the physical open chain. -/
def openDensity (q : Channel) (L : ℕ) : Chain.Space L :=
  ∑ i : Fin L, density annihilator q i

def openExpect (p : Model) {L : ℕ} (X : Chain.Space L) :=
  Thermal.gibbs p.β (Chain.H L p.U p.μ p.h) X

def openCov (p : Model) {L : ℕ} (X Y : Chain.Space L) :=
  openExpect p (X * Y) - openExpect p X * openExpect p Y

/-- Centering is included, so no symmetry or vanishing mean is assumed. -/
def openVariance (p : Model) (q : Channel) (L : ℕ) : ℝ :=
  (openCov p (openDensity q L) (openDensity q L)).re

def openSites (L : ℕ) := Finset.Icc (1:ℤ) L

def openPos (i : Fin L) : ℤ := (i.val : ℤ) + 1

theorem openPos_mem (i : Fin L) : openPos i ∈ openSites L := by
  rw [openPos, openSites, Finset.mem_Icc]
  omega

theorem openSites_mem_box {x : ℤ} (hx : x ∈ openSites L) : x ∈ box L := by
  rw [openSites, Finset.mem_Icc] at hx
  rw [mem_box]
  omega

theorem openPos_injective (L : ℕ) : Function.Injective (openPos (L := L)) := by
  intro i j h
  simp only [openPos] at h
  exact Fin.ext (by omega)

def openEmb (L : ℕ) : Fin L ↪ Fin (2*L+1) where
  toFun i := site L (openPos i)
  inj' i j he := openPos_injective L (site_inj (openSites_mem_box (openPos_mem i))
    (openSites_mem_box (openPos_mem j)) he)

def openGen (L : ℕ) (i : Fin L) := annihilator (openEmb L i)

abbrev OpenMatches (X : Chain.Space L) (Y : Mat L) :=
  Matches annihilator (openGen L) Set.univ X Y

theorem sum_openPos {A : Type*} [AddCommMonoid A] (f : ℤ → A) :
    (∑ i : Fin L, f (openPos i)) = ∑ x ∈ openSites L, f x := by
  refine Finset.sum_bij (fun i _ => openPos i) (fun i _ => openPos_mem i)
    (fun _ _ _ _ h => openPos_injective L h) ?_ (fun _ _ => rfl)
  intro x hx
  rw [openSites, Finset.mem_Icc] at hx
  exact ⟨⟨(x-1).toNat, by omega⟩, Finset.mem_univ _, by simp only [openPos]; omega⟩

theorem sum_openH_bonds (L : ℕ) :
    (∑ x ∈ openSites L, if x+1 ∈ box L then
        bond annihilator (site L x) (site L (x+1)) else 0) =
      ∑ e ∈ Chain.openBonds L, bond (openGen L) e.1 e.2 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x hx =>
    (⟨(x-1).toNat, by
        simp only [Finset.mem_filter, openSites, Finset.mem_Icc] at hx; omega⟩,
     ⟨x.toNat, by
        simp only [Finset.mem_filter, openSites, Finset.mem_Icc, mem_box] at hx; omega⟩))
    (fun e _ => openPos e.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, openSites, Finset.mem_Icc, mem_box] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    simp only [Finset.mem_filter, openSites, Finset.mem_Icc, mem_box, openPos]
    omega
  · intro x hx
    simp only [Finset.mem_filter, openSites, Finset.mem_Icc, mem_box] at hx
    simp only [openPos]
    omega
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    apply Prod.ext <;> apply Fin.ext <;> simp only [openPos] <;> omega
  · intro x hx
    simp only [Finset.mem_filter, openSites, Finset.mem_Icc, mem_box] at hx
    have he (a b : Fin L) : bond (openGen L) a b =
        bond annihilator (site L (openPos a)) (site L (openPos b)) := rfl
    rw [he]
    congr 2 <;> simp only [openPos] <;> omega

theorem openH_eq (L : ℕ) :
    H p L (openSites L) =
      hamiltonian (openGen L) Finset.univ (Chain.openBonds L) p.U p.μ p.h := by
  unfold H term
  rw [Finset.sum_congr rfl (fun _ hi => ite_eq_left (openSites_mem_box hi)),
    Finset.sum_sub_distrib, sum_openH_bonds, ← sum_openPos]
  unfold onsite hamiltonian
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hi (a : Fin L) :
      interaction (openGen L) a = interaction annihilator (site L (openPos a)) := rfl
  have hq (a : Fin L) : charge (openGen L) a = charge annihilator (site L (openPos a)) := rfl
  have hs (a : Fin L) : spinZ (openGen L) a = spinZ annihilator (site L (openPos a)) := rfl
  simp only [hi, hq, hs]
  abel

theorem openMatch_hop (a b : Fin L) (s : Spin) :
    OpenMatches (hop annihilator a b s) (hop (openGen L) a b s) :=
  (Matches.gen (Set.mem_univ a) s).star.mul (Matches.gen (Set.mem_univ b) s)

theorem openMatch_H (L : ℕ) :
    OpenMatches (Chain.H L p.U p.μ p.h) (H p L (openSites L)) := by
  rw [openH_eq, Chain.H, hamiltonian, hamiltonian]
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum ?_) _)
  · rintro ⟨a,b⟩ _
    exact ((openMatch_hop a b .up).add (openMatch_hop a b .down)).add
      ((openMatch_hop b a .up).add (openMatch_hop b a .down))
  · intro a _
    have h (s : Spin) := (openMatch_hop a a s).sub (Matches.one.smul (1/2))
    exact (h .up).mul (h .down)
  · intro a _
    exact (((openMatch_hop a a .up).add (openMatch_hop a a .down)).sub Matches.one).smul _
  · intro a _
    exact ((openMatch_hop a a .up).sub (openMatch_hop a a .down)).smul _

theorem openMatch_density (i : Fin L) :
    OpenMatches (density annihilator q i) (dens L q (openPos i)) := by
  cases q
  · exact ((openMatch_hop i i .up).sub (openMatch_hop i i .down)).smul _
  · exact (((openMatch_hop i i .up).add (openMatch_hop i i .down)).sub Matches.one).smul _

theorem openMatch_expect {X : Chain.Space L} {Y : Mat L} (h : OpenMatches X Y) :
    openExpect p X = expect p L (openSites L) Y :=
  (openMatch_H p L).gibbs_eq h (car_chain _) ((car_chain _).reindex (openEmb L)) _

theorem openMatch_cov {X X' : Chain.Space L} {Y Y' : Mat L}
    (h : OpenMatches X Y) (h' : OpenMatches X' Y') :
    openCov p X X' = cov p L (openSites L) Y Y' := by
  rw [openCov, cov, openMatch_expect p (h.mul h'), openMatch_expect p h, openMatch_expect p h']

theorem openExpect_sum {ι : Type*} (s : Finset ι) (f : ι → Chain.Space L) :
    openExpect p (∑ i ∈ s, f i) = ∑ i ∈ s, openExpect p (f i) := by
  rw [openExpect, Thermal.gibbs, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  rfl

theorem openCov_sum_right {ι : Type*} (s : Finset ι) (X : Chain.Space L)
    (f : ι → Chain.Space L) :
    openCov p X (∑ i ∈ s, f i) = ∑ i ∈ s, openCov p X (f i) := by
  rw [openCov, Finset.mul_sum, openExpect_sum, openExpect_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rfl

theorem openCov_sum_left {ι : Type*} (s : Finset ι) (f : ι → Chain.Space L)
    (Y : Chain.Space L) :
    openCov p (∑ i ∈ s, f i) Y = ∑ i ∈ s, openCov p (f i) Y := by
  rw [openCov, Finset.sum_mul, openExpect_sum, openExpect_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  rfl

end Hubbard.Line

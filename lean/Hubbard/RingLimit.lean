module

public import Hubbard.SeamComparison
public import Hubbard.RingHamiltonian

/-!
# Thermodynamic limit on the actual periodic Fock spaces

A matrix supported strictly inside the box has a unique realization on
the even ring. Equality of normalized CAR traces cancels the extra site
exactly. The quantitative comparison holds independently of the parity
of the length, the observable or the sign of the inverse temperature.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {n r N : ℕ} {X Y : Family}
  {A B : Chain.Space (2*n)} {U V : Mat n}

theorem ring_gibbs_even (hn : 0 < n) (hx : EvenMatches A U) :
    Thermal.gibbs p.β (ringH p (2*n)) A =
      Thermal.gibbs p.β (H p n (box n) + evenSeam p n) U :=
  (ringH_even p hn).gibbs_eq hx (car_chain _) ((car_chain _).reindex (addSite _)) _

theorem ring_corr_even (hn : 0 < n) (hx : EvenMatches A U) (hy : EvenMatches B V) (t : ℝ) :
    Thermal.corr p.β t (ringH p (2*n)) A B =
      Thermal.corr p.β t (H p n (box n) + evenSeam p n) U V :=
  (ringH_even p hn).corr_eq hx hy (car_chain _) ((car_chain _).reindex (addSite _)) _ _

theorem evenMatches_unique (hx : EvenMatches A U) (hy : EvenMatches B U) : A = B :=
  hx.unique_left hy (car_chain _) ((car_chain _).reindex (addSite _))

theorem evenMatches_norm_eq (hx : EvenMatches A U) : ‖A‖ = ‖U‖ :=
  hx.norm_eq (car_chain _) ((car_chain _).reindex (addSite _))

/-- All CAR polynomials supported away from the spare site descend to the even ring. -/
theorem exists_evenMatches (hu : U ∈ supp n (box r : Set ℤ)) (hr : r < n) :
    ∃ A : Chain.Space (2*n), EvenMatches A U := by
  unfold supp alg at hu
  induction hu using StarAlgebra.adjoin_induction with
  | mem z h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    have hi' : pos i ∈ box r := hi
    rw [mem_box, pos] at hi'
    let j : Fin (2*n) := ⟨i.val, by omega⟩
    exact ⟨_, evenMatch_gen j s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Matches.one.smul z⟩
  | add _ _ _ _ h h' =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hb⟩ := h'
    exact ⟨_,ha.add hb⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hb⟩ := h'
    exact ⟨_,ha.mul hb⟩
  | star _ _ h =>
    obtain ⟨_,ha⟩ := h
    exact ⟨_,ha.star⟩

open Classical in
/-- Read an observable in the even representation. The fallback value is
irrelevant for a fixed local family once its support fits the physical sites. -/
def evenRead (U : Mat n) : Chain.Space (2*n) :=
  if h : ∃ A, EvenMatches A U then h.choose else 0

theorem evenRead_matches (hu : U ∈ supp n (box r : Set ℤ)) (hr : r < n) :
    EvenMatches (evenRead U) U := by
  have h := exists_evenMatches hu hr
  rw [evenRead, dite_eq_left h]
  exact h.choose_spec

theorem evenRead_eq (hx : EvenMatches A U) : evenRead U = A := by
  have h : ∃ A, EvenMatches A U := ⟨_,hx⟩
  rw [evenRead, dite_eq_left h]
  exact evenMatches_unique h.choose_spec hx

theorem LocalAt.evenRead_matches (hx : LocalAt r X) (hr : r < n) :
    EvenMatches (evenRead (X n)) (X n) :=
  Hubbard.Line.evenRead_matches (hx.mem n hr.le) hr

theorem Local.evenRead_eventually (hx : Local X) :
    ∀ᶠ n in atTop, EvenMatches (evenRead (X n)) (X n) := by
  obtain ⟨r,hr⟩ := hx
  exact (eventually_gt_atTop r).mono fun _ hn => hr.evenRead_matches hn

/-- Opening the actual even ring by deleting its wrapping bond and restoring
the extra endpoint of the centred box. -/
theorem ring_compare_even (hu : U ∈ supp n (box r : Set ℤ)) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n)) (evenRead U) - expect p n (box n) U‖ ≤
      seamRate p ^ N * (‖U‖ + ‖U‖) := by
  rw [ring_gibbs_even p (by omega) (evenRead_matches hu (by omega))]
  exact seam_compare p (evenSeam_isSeam p (by omega)) hu hn

theorem ring_compare_odd (hu : U ∈ supp n (box r : Set ℤ)) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n+1)) U - expect p n (box n) U‖ ≤
      seamRate p ^ N * (‖U‖ + ‖U‖) := by
  rw [ringH_odd]
  exact seam_compare p (oddSeam_isSeam p n) hu hn

theorem LocalAt.ring_error_even (hx : LocalAt r X) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n)) (evenRead (X n)) - omega p X‖ ≤
      2 * ‖X r‖ * seamRate p ^ N + 8 * ‖X r‖ * rate p ^ N := by
  rw [ring_gibbs_even p (by omega) (hx.evenRead_matches (by omega))]
  exact hx.seam_error p (evenSeam_isSeam p (by omega)) hn

theorem LocalAt.ring_error_odd (hx : LocalAt r X) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n+1)) (X n) - omega p X‖ ≤
      2 * ‖X r‖ * seamRate p ^ N + 8 * ‖X r‖ * rate p ^ N := by
  rw [ringH_odd]
  exact hx.seam_error p (oddSeam_isSeam p n) hn

theorem Quasi.ring_limit_odd (hx : Quasi X) :
    Tendsto (fun n => Thermal.gibbs p.β (ringH p (2*n+1)) (X n)) atTop
      (𝓝 (state p (ofQuasi hx))) := by
  simpa only [ringH_odd] using hx.oddRing_tendsto p

theorem Quasi.ring_limit_even {A : (n : ℕ) → Chain.Space (2*n)} (hx : Quasi X)
    (ha : ∀ᶠ n in atTop, EvenMatches (A n) (X n)) :
    Tendsto (fun n => Thermal.gibbs p.β (ringH p (2*n)) (A n)) atTop
      (𝓝 (state p (ofQuasi hx))) := by
  refine (hx.evenRing_tendsto p).congr' ?_
  filter_upwards [eventually_gt_atTop 0,ha] with n hn hA
  exact (ring_gibbs_even p hn hA).symm

/-- Every local family has an actual realization on the even rings, without
a hypothesis on the existence of a representative. -/
theorem Local.ring_limit_even (hx : Local X) :
    Tendsto (fun n => Thermal.gibbs p.β (ringH p (2*n)) (evenRead (X n))) atTop
      (𝓝 (state p (ofQuasi hx.quasi))) :=
  hx.quasi.ring_limit_even p hx.evenRead_eventually

end Hubbard.Line
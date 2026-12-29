module

public import Hubbard.RingLimit

/-!
# Opening a ring without changing the number of physical sites

For even length the open and periodic matrices are both represented on
the first 2n sites. The two comparisons use the same reference box, so
their sum costs only a constant independent of the observable's support.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {n r N : ℕ} {X : Family} {A : Chain.Space (2*n)} {U : Mat n}

def evenOpenSeam (n : ℕ) : Mat n :=
  -term n p.U p.μ p.h n + bond annihilator (site n ((n:ℤ)-1)) (site n n)

theorem evenOpenSeam_isSeam (hn : 0 < n) : IsSeam p (evenOpenSeam p n) := by
  constructor
  · rw [evenOpenSeam, star_add, star_neg, term_self, bond_self]
  · rw [evenOpenSeam]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add (norm_term ..) (norm_bond ..)).trans ?_
    unfold strength
    linarith [abs_nonneg p.U, abs_nonneg p.μ, abs_nonneg p.h]
  · have he : evenOpenSeam p n = evenSeam p n +
        bond annihilator (site n ((n:ℤ)-1)) (site n (-(n:ℤ))) := by
      rw [evenSeam, sub_add_cancel]; rfl
    rw [he]
    refine (evenSeam_isSeam p hn).supported.add (bond_supported ?_ ?_ ?_ ?_)
    all_goals simp only [mem_box, shell, Set.mem_ofPred_eq]; omega

theorem openH_even (hn : 0 < n) :
    EvenMatches (Chain.H (2*n) p.U p.μ p.h) (H p n (box n) + evenOpenSeam p n) := by
  have he : H p n (box n) + evenOpenSeam p n =
      hamiltonian (evenGen n) Finset.univ (Chain.openBonds (2*n)) p.U p.μ p.h := by
    rw [open_succ p hn, evenOpenSeam]
    abel
  rw [he, Chain.H]
  exact evenMatch_hamiltonian p _

theorem open_gibbs_even (hn : 0 < n) (hx : EvenMatches A U) :
    Thermal.gibbs p.β (Chain.H (2*n) p.U p.μ p.h) A =
      Thermal.gibbs p.β (H p n (box n) + evenOpenSeam p n) U :=
  (openH_even p hn).gibbs_eq hx (car_chain _) ((car_chain _).reindex (addSite _)) _

/-- The two physical Gibbs expectations have exactly the same dimension. -/
theorem ring_open_even (hu : U ∈ supp n (box r : Set ℤ)) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n)) (evenRead U) -
      Thermal.gibbs p.β (Chain.H (2*n) p.U p.μ p.h) (evenRead U)‖ ≤
      4 * ‖evenRead U‖ * seamRate p ^ N := by
  have h := evenRead_matches hu (show r < n by omega)
  rw [open_gibbs_even p (by omega) h, evenMatches_norm_eq h]
  have he := seam_compare p (evenOpenSeam_isSeam p (by omega)) hu hn
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (expect p n (box n) U) _).trans
    ((add_le_add (ring_compare_even p hu hn) he).trans (le_of_eq (by ring)))

theorem ring_open_odd (hu : U ∈ supp n (box r : Set ℤ)) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (ringH p (2*n+1)) U -
      Thermal.gibbs p.β (Chain.H (2*n+1) p.U p.μ p.h) U‖ ≤
      2 * ‖U‖ * seamRate p ^ N := by
  rw [← H_full]
  exact (ring_compare_odd p hu hn).trans (le_of_eq (by ring))

theorem LocalAt.open_error_even (hx : LocalAt r X) (hn : r+N+1 ≤ n) :
    ‖Thermal.gibbs p.β (Chain.H (2*n) p.U p.μ p.h) (evenRead (X n)) - omega p X‖ ≤
      2 * ‖X r‖ * seamRate p ^ N + 8 * ‖X r‖ * rate p ^ N := by
  rw [open_gibbs_even p (by omega) (hx.evenRead_matches (by omega))]
  exact hx.seam_error p (evenOpenSeam_isSeam p (by omega)) hn

/-- A single sequence indexed by the actual number of physical sites. -/
def ringMean (Y : Family) (L : ℕ) : ℂ :=
  let n := L/2
  if L%2 = 0 then Thermal.gibbs p.β (ringH p (2*n)) (evenRead (Y n))
  else Thermal.gibbs p.β (ringH p (2*n+1)) (Y n)

@[simp] theorem ringMean_even (Y : Family) (n : ℕ) :
    ringMean p Y (2*n) = Thermal.gibbs p.β (ringH p (2*n)) (evenRead (Y n)) := by
  simp only [ringMean, show 2*n%2 = 0 by omega, ite_true]
  exact congrArg (fun m => Thermal.gibbs p.β (ringH p (2*m)) (evenRead (Y m)))
    (show 2*n/2 = n by omega)

@[simp] theorem ringMean_odd (Y : Family) (n : ℕ) :
    ringMean p Y (2*n+1) = Thermal.gibbs p.β (ringH p (2*n+1)) (Y n) := by
  simp only [ringMean, ite_eq_right (show (2*n+1)%2 ≠ 0 by omega)]
  exact congrArg (fun m => Thermal.gibbs p.β (ringH p (2*m+1)) (Y m))
    (show (2*n+1)/2 = n by omega)

theorem LocalAt.ring_error (hx : LocalAt r X) {L : ℕ} (hL : 2*(r+N+1) ≤ L) :
    ‖ringMean p X L - omega p X‖ ≤
      2 * ‖X r‖ * seamRate p ^ N + 8 * ‖X r‖ * rate p ^ N := by
  let n := L/2
  have hn : r+N+1 ≤ n := by unfold n; omega
  have hor : L = 2*n ∨ L = 2*n+1 := by unfold n; omega
  rcases hor with he | he
  · rw [he, ringMean_even]
    exact hx.ring_error_even p hn
  · rw [he, ringMean_odd]
    exact hx.ring_error_odd p hn

theorem Local.ring_limit (hx : Local X) :
    Tendsto (ringMean p X) atTop (𝓝 (state p (ofQuasi hx.quasi))) := by
  rw [state_ofQuasi, Metric.tendsto_nhds]
  obtain ⟨r,hr⟩ := hx
  intro ε hε
  have ht := ((seamRate_tendsto p).const_mul (2 * ‖X r‖)).add
    ((rate_tendsto p).const_mul (8 * ‖X r‖))
  rw [mul_zero, mul_zero, zero_add] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (2*(r+N+1))] with L hL
  rw [dist_eq_norm]
  exact (hr.ring_error p hL).trans_lt hN

end Hubbard.Line
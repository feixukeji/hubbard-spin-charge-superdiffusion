module

public import Hubbard.SeamDynamics

/-!
# Complex-time thermodynamic limit along all physical lengths

A local family is read in the CAR representation of the actual chain
of length L. The even-length conversion is trace preserving on the
interior subalgebra. Both periodic and free ends give the same answer.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) (periodic : Bool) {X Y : Family} {n : ℕ}

def lengthH (L : ℕ) : Chain.Space L :=
  if periodic then ringH p L else Chain.H L p.U p.μ p.h

def readAtLength (X : Family) (L : ℕ) : Chain.Space L :=
  if h : 2*(L/2) = L then cast (congrArg Chain.Space h) (evenRead (X (L/2)))
  else cast (congrArg Chain.Space (show 2*(L/2)+1 = L by omega)) (X (L/2))

@[simp] theorem readAtLength_even (X : Family) (n : ℕ) :
    readAtLength X (2*n) = evenRead (X n) := by
  rw [readAtLength, dite_eq_left (by omega)]
  have he (m : ℕ) (hm : m = n) (h : 2*m = 2*n) :
      cast (congrArg Chain.Space h) (evenRead (X m)) = evenRead (X n) := by
    subst m
    rfl
  exact he _ (by omega) (by omega)

@[simp] theorem readAtLength_odd (X : Family) (n : ℕ) :
    readAtLength X (2*n+1) = X n := by
  rw [readAtLength, dite_eq_right (by omega)]
  have he (m : ℕ) (hm : m = n) (h : 2*m+1 = 2*n+1) :
      cast (congrArg Chain.Space h) (X m) = X n := by
    subst m
    rfl
  exact he _ (by omega) (by omega)

def lengthCorrelation (X Y : Family) (L : ℕ) (z : ℂ) :=
  let K := lengthH p periodic L
  let A := readAtLength X L
  let D := readAtLength Y L
  Thermal.gibbs p.β K (D * (exp ((Complex.I*z) • K) * A * exp (-((Complex.I*z) • K))))

theorem lengthCorrelation_real (X Y : Family) (L : ℕ) (t : ℝ) :
    lengthCorrelation p periodic X Y L t =
      Thermal.corr p.β t (lengthH p periodic L) (readAtLength Y L) (readAtLength X L) := by
  simp only [lengthCorrelation, Thermal.corr, Thermal.evolve, neg_mul, neg_smul]

def evenEnd : Family := if periodic then evenSeam p else evenOpenSeam p

def oddEnd (periodic : Bool) : Family := if periodic then oddSeam else 0

theorem lengthH_even (hn : 0 < n) :
    EvenMatches (lengthH p periodic (2*n)) (H p n (box n) + evenEnd p periodic n) := by
  cases periodic
  · exact openH_even p hn
  · exact ringH_even p hn

theorem lengthH_odd (n : ℕ) :
    lengthH p periodic (2*n+1) = H p n (box n) + oddEnd periodic n := by
  cases periodic
  · simp only [lengthH, Bool.false_eq_true, ite_false, oddEnd, Pi.zero_apply, add_zero, H_full]
  · exact ringH_odd p n

theorem lengthCorrelation_even (hn : 0 < n)
    (hx : EvenMatches (evenRead (X n)) (X n)) (hy : EvenMatches (evenRead (Y n)) (Y n)) :
    lengthCorrelation p periodic X Y (2*n) = seamCorrelation p (evenEnd p periodic) X Y n := by
  funext z
  simp only [lengthCorrelation, readAtLength_even, seamCorrelation, seamAct]
  have hk := lengthH_even p periodic hn
  have he := hk.smul (Complex.I * z)
  exact hk.gibbs_eq (hy.mul ((he.exp.mul hx).mul he.neg.exp))
    (car_chain _) ((car_chain _).reindex (addSite _)) _

theorem lengthCorrelation_odd (X Y : Family) (n : ℕ) :
    lengthCorrelation p periodic X Y (2*n+1) = seamCorrelation p (oddEnd periodic) X Y n := by
  funext z
  simp only [lengthCorrelation, readAtLength_odd, lengthH_odd, seamCorrelation, seamAct]

theorem Local.lengthCorrelation_limit (hx : Local X) (hy : Local Y) :
    TendstoLocallyUniformly (lengthCorrelation p periodic X Y) (correlation p X Y) atTop := by
  have he : ∀ᶠ n in atTop, IsSeam p (evenEnd p periodic n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    cases periodic
    · exact evenOpenSeam_isSeam p hn
    · exact evenSeam_isSeam p hn
  have ho : ∀ᶠ n in atTop, IsSeam p (oddEnd periodic n) := by
    apply Eventually.of_forall
    intro n
    cases periodic
    · exact zero_isSeam p n
    · exact oddSeam_isSeam p n
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hk
  have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (hx.seamCorrelation_limit p hy.quasi he) K hk
  have h₂ := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (hx.seamCorrelation_limit p hy.quasi ho) K hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((((Metric.tendstoUniformlyOn_iff.mp h₁ ε hε).and
    (Metric.tendstoUniformlyOn_iff.mp h₂ ε hε)).and hx.evenRead_eventually).and
      hy.evenRead_eventually).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  let m := L/2
  obtain ⟨⟨⟨⟨he',ho'⟩,hx'⟩,hy'⟩,hm⟩ := hN m (by unfold m; omega)
  rcases (show L = 2*m ∨ L = 2*m+1 by unfold m; omega) with h|h
  · rw [h, lengthCorrelation_even p periodic hm hx' hy']
    exact he'
  · rw [h, lengthCorrelation_odd]
    exact ho'

end Hubbard.Line

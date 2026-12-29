module

public import Hubbard.YangianEdgeSpin
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The half-line thermodynamic limit at the endpoint

The left endpoint remains fixed at site one. Only the right cuts are
used in comparing boxes, retaining the actual last on-site operator.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {L M B r N : ℕ} {X : Family}

def halfInterior (B : ℕ) := Finset.Ico (1:ℤ) B

def halfFinite (X : Family) (L : ℕ) := expect p L (openSites L) (X L)

def halfExpectation (X : Family) := limUnder atTop (halfFinite p X)

theorem same_halfInterior (hBL : B ≤ L) (hLM : L ≤ M) :
    Same hLM (H p L (halfInterior B)) (H p M (halfInterior B)) := by
  refine Matches.sum fun i hi => ?_
  rw [halfInterior, Finset.mem_Ico] at hi
  exact same_term hLM (by rw [mem_box]; omega) (by rw [mem_box]; omega) _ _ _

theorem LocalAt.compare_halfInterior (hx : LocalAt r X) (hr : r + N ≤ B) (hb : B ≤ L) :
    ‖halfFinite p X L - expect p L (halfInterior B) (X L)‖ ≤
      rate p ^ N * (‖X r‖ + ‖X r‖) := by
  have hn : r ≤ L := by omega
  rw [hx.norm_eq le_rfl hn]
  refine compare_right p (a := r) (supp_mono ?_ (hx.mem L hn)) ?_
  · intro i hi
    exact (mem_box.mp hi).2
  · intro i hi
    rw [openSites, halfInterior, Finset.mem_Icc, Finset.mem_Ico]
    omega

theorem LocalAt.compare_half (hx : LocalAt r X) (hn : r+N ≤ L) (hm : L ≤ M) :
    ‖halfFinite p X L - halfFinite p X M‖ ≤ 4 * ‖X r‖ * rate p ^ N := by
  have h₁ := hx.compare_halfInterior p hn le_rfl
  have h₂ := hx.compare_halfInterior p hn hm
  have he : expect p L (halfInterior L) (X L) = expect p M (halfInterior L) (X M) :=
    (same_halfInterior p le_rfl hm).gibbs_eq (hx.same L (by omega) M hm)
      (car_chain _) ((car_chain _).reindex (centre hm)) _
  rw [he] at h₁
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (expect p M (halfInterior L) (X M)) _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem Local.half_tendsto (hx : Local X) :
    Tendsto (halfFinite p X) atTop (𝓝 (halfExpectation p X)) := by
  suffices h : CauchySeq (halfFinite p X) from h.tendsto_limUnder
  obtain ⟨r, hr⟩ := hx
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht := (rate_tendsto p).const_mul (4 * ‖X r‖)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨r+N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  rcases le_total n m with h | h
  · exact (hr.compare_half p hn h).trans_lt hN
  · rw [norm_sub_rev]
    exact (hr.compare_half p hm h).trans_lt hN

theorem LocalAt.half_error (hx : LocalAt r X) (hn : r+N ≤ L) :
    ‖halfFinite p X L - halfExpectation p X‖ ≤ 4 * ‖X r‖ * rate p ^ N := by
  have ht := (Local.half_tendsto p (X := X) ⟨r,hx⟩)
  exact le_of_tendsto (tendsto_const_nhds.sub ht).norm
    ((eventually_ge_atTop L).mono fun _ hm => hx.compare_half p hn hm)

/-- The full endpoint spin response on the physical chain of length L+1. -/
def edgeResponse (L : ℕ) : ℂ :=
  openExpect p (spinZ annihilator 0 * openDensity .spin (L+1))

def edgePair (L i : ℕ) : ℂ :=
  if h : i < L+1 then openExpect p
    (spinZ annihilator 0 * spinZ annihilator (⟨i,h⟩ : Fin (L+1))) else 0

def halfPair (i : ℕ) : ℂ :=
  halfExpectation p (densityAt .spin 1 * densityAt .spin ((i:ℤ)+1))

def halfResponse : ℂ := ∑' i, halfPair p i

theorem edgePair_eq (i : Fin (L+1)) :
    edgePair p L i.val = openExpect p (spinZ annihilator 0 * spinZ annihilator i) :=
  dite_eq_left i.isLt

theorem edgePair_bound (hf : p.h = 0) (L i : ℕ) :
    ‖edgePair p L i‖ ≤ 8 * rate p ^ i := by
  have hp := rate_pos p
  unfold edgePair
  split
  · next h => exact edge_spin_bound p hf ⟨i,h⟩
  · rw [norm_zero]; positivity

theorem edgePair_tendsto (i : ℕ) :
    Tendsto (fun L => edgePair p L i) atTop (𝓝 (halfPair p i)) := by
  have h := ((densityAt_local .spin 1).mul (densityAt_local .spin ((i:ℤ)+1))).half_tendsto p
  refine (h.comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop i] with L hL
  rw [edgePair, dite_eq_left (show i < L+1 by omega)]
  have he := openMatch_expect p ((openMatch_density .spin (0:Fin (L+1))).mul
    (openMatch_density .spin (⟨i,by omega⟩ : Fin (L+1))))
  simp only [openPos, Fin.val_zero, Nat.cast_zero, zero_add] at he
  exact he.symm

theorem halfPair_bound (hf : p.h = 0) (i : ℕ) :
    ‖halfPair p i‖ ≤ 8 * rate p ^ i := le_of_tendsto (edgePair_tendsto p i).norm
  (Eventually.of_forall fun L => edgePair_bound p hf L i)

theorem halfPair_summable (hf : p.h = 0) : Summable (halfPair p) :=
  ((summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p)).mul_left 8).of_norm_bounded
    (halfPair_bound p hf)

theorem edgeResponse_eq (L : ℕ) :
    edgeResponse p L = ∑ i ∈ Finset.range (L+1), edgePair p L i := by
  rw [edgeResponse, openDensity, Finset.mul_sum, openExpect_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => (edgePair_eq p i).symm

theorem edgeResponse_limit (hf : p.h = 0) :
    Tendsto (edgeResponse p) atTop (𝓝 (halfResponse p)) := by
  have h := tendsto_tsum_of_dominated_convergence (f := edgePair p) (g := halfPair p)
    ((summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p)).mul_left 8)
    (edgePair_tendsto p) (Eventually.of_forall (edgePair_bound p hf))
  refine h.congr fun L => ?_
  rw [edgeResponse_eq, tsum_eq_sum (s := Finset.range (L+1))]
  intro i hi
  exact dite_eq_right (fun h => hi (Finset.mem_range.mpr h))

end Hubbard.Line

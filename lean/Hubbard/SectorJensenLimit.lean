module

public import Hubbard.SectorJensenAverage

/-!
# Local sector limits from a sixth moment and a projection probability

All finite observables and projections are matrices on the physical
Fock space. The estimates are only needed eventually. In particular
the construction may start with a ring too small to fit the observable.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Line

variable {p : Model} {c C : ℝ}

theorem sixth_rate {d m r l : ℝ} (hl : 1 ≤ l) (hc : 0 < c) (hC : 0 ≤ C)
    (hr : c / (l+1)^2 ≤ r) (hm : m ≤ C * l^3) (hd : d^6 ≤ m / l^6 / r) :
    d^6 ≤ (4*C/c) / l := by
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  calc
    _ ≤ m / l^6 / r := hd
    _ ≤ C * l^3 / l^6 / r :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm (by positivity)) hr'.le
    _ ≤ C * l^3 / l^6 / (c / (l+1)^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hr
    _ = C * (l+1)^2 / (c * l^3) := by field_simp
    _ ≤ C * (2*l)^2 / (c * l^3) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC)
        (by positivity)
    _ = (4*C/c) / l := by field_simp; ring

theorem IsSector.sixth_rate {L : ℕ} [NeZero L] {P A : Chain.Space L} (h : IsSector p P)
    (hc : 0 < c) (hC : 0 ≤ C) (hp : c / ((L:ℝ)+1)^2 ≤ (ringExpect p P).re)
    (hA : star A = A) (hm : ‖ringExpect p (centerSum p A ^ 6)‖ ≤ C * (L:ℝ)^3) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤ (4*C/c) / L :=
  Sector.sixth_rate (by exact_mod_cast (NeZero.one_le : 1 ≤ L)) hc hC hp hm
    (h.jensen_sum (lt_of_lt_of_le (by positivity) hp) hA)

/-- Hypotheses at a given length, with the nonempty instance kept internal. -/
def Estimates {L : ℕ} (p : Model) (P A : Chain.Space L) (c C : ℝ) : Prop :=
  ∃ _hL : NeZero L, IsSector p P ∧ star A = A ∧
    c / ((L:ℝ)+1)^2 ≤ (ringExpect p P).re ∧
    ‖ringExpect p (centerSum p A ^ 6)‖ ≤ C * (L:ℝ)^3

theorem Estimates.bound {L : ℕ} {P A : Chain.Space L} (h : Estimates p P A c C)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤ (4*C/c) / L := by
  obtain ⟨hL,hs,ha,hp,hm⟩ := h
  exact hs.sixth_rate hc hC hp ha hm

theorem conditioned_sub_tendsto_zero {l : ℕ → ℕ} {P A : (i : ℕ) → Chain.Space (l i)}
    (hl : Tendsto l atTop atTop) (hc : 0 < c) (hC : 0 ≤ C)
    (he : ∀ᶠ i in atTop, Estimates p (P i) (A i) c C) :
    Tendsto (fun i => conditioned p (P i) (A i) - ringExpect p (A i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (4*C/c) / (l i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he,ht.eventually (gt_mem_nhds (pow_pos hε 6))] with i hi hb
  rw [dist_zero_right]
  exact lt_of_not_ge fun hle =>
    (not_lt_of_ge (pow_le_pow_left₀ hε.le hle 6)) ((hi.bound hc hC).trans_lt hb)

theorem conditioned_tendsto {l : ℕ → ℕ} {P A : (i : ℕ) → Chain.Space (l i)} {z : ℂ}
    (hl : Tendsto l atTop atTop) (hc : 0 < c) (hC : 0 ≤ C)
    (he : ∀ᶠ i in atTop, Estimates p (P i) (A i) c C)
    (ha : Tendsto (fun i => ringExpect p (A i)) atTop (𝓝 z)) :
    Tendsto (fun i => conditioned p (P i) (A i)) atTop (𝓝 z) := by
  simpa only [sub_add_cancel,zero_add] using
    (conditioned_sub_tendsto_zero (P := P) (A := A) hl hc hC he).add ha

/-- The actual local CAR state on the line, along all even lengths. -/
theorem conditioned_local_limit {X : Family} {P : (n : ℕ) → Chain.Space (2*n)}
    (hx : Local X) (hc : 0 < c) (hC : 0 ≤ C)
    (he : ∀ᶠ n in atTop, Estimates p (P n) (evenRead (X n)) c C) :
    Tendsto (fun n => conditioned p (P n) (evenRead (X n))) atTop
      (𝓝 (state p (ofQuasi hx.quasi))) := by
  refine conditioned_tendsto (l := fun n => 2*n) (A := fun n => evenRead (X n))
    (P := P) ?_ hc hC he (hx.ring_limit_even p)
  exact tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id

end Hubbard.Sector

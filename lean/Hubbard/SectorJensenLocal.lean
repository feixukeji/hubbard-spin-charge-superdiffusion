module

public import Hubbard.SectorJensenPhysical
public import Hubbard.RingCumulantRead

/-! # Equivalence of ensembles on the local CAR algebra along even rings -/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Line

def zeroMean (p : Model) (s q : Bool) (X : Family) (n : ℕ) :=
  conditioned p (zeroProjection s q (2*n)) (evenRead (X n))

theorem local_limit_of_probability {X : Family} {p : Model}
    {P : (n : ℕ) → Chain.Space (2*n)} (hx : Local X) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n : ℕ in atTop, ∃ _hn : NeZero n, IsSector p (P n) ∧
      flip (2*n) (P n) = P n ∧ c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (P n)).re) :
    Tendsto (fun n => conditioned p (P n) (evenRead (X n))) atTop
      (𝓝 (state p (ofQuasi hx.quasi))) := by
  have hu : Tendsto (fun n => ringExpect p (evenRead (X n))) atTop
      (𝓝 (state p (ofQuasi hx.quasi))) := hx.ring_limit_even p
  suffices hh : Tendsto (fun n => conditioned p (P n) (evenRead (X n)) - ringExpect p (evenRead (X n)))
      atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hh.add hu
  obtain ⟨R,hR⟩ := hx
  let K := 4 * ringSixthCost p R (2*(4*‖X R‖)) / c
  have hl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have ht : Tendsto (fun n : ℕ => K / ((2*n:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hp,eventually_gt_atTop R,ht.eventually (gt_mem_nhds (pow_pos hε 6))]
    with n hpn hn hb
  obtain ⟨_hn,hs,hf,hpn⟩ := hpn
  have hnorm : ‖evenRead (X n)‖ ≤ ‖X R‖ :=
    ((evenMatches_norm_eq (hR.evenRead_matches hn)).trans (hR.norm_eq le_rfl hn.le).symm).le
  have h := hs.local_bound hf hc hpn (hR.evenRead_mem hn) hnorm
  rw [dist_zero_right]
  exact lt_of_not_ge fun hle =>
    (not_lt_of_ge (pow_le_pow_left₀ hε.le hle 6)) (h.trans_lt hb)

theorem zeroMean_limit_of_probability {X : Family} {p : Model}
    (s q : Bool) (hx : Local X) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n : ℕ in atTop, c / (((2*n:ℕ):ℝ)+1)^2 ≤
         (ringExpect p (zeroProjection s q (2*n))).re) :
    Tendsto (zeroMean p s q X) atTop (𝓝 (state p (ofQuasi hx.quasi))) := by
  apply local_limit_of_probability (P := fun n => zeroProjection s q (2*n)) hx hc
  filter_upwards [hp,eventually_gt_atTop (0 : ℕ)] with n hpn hn
  let hn' : NeZero n := ⟨by omega⟩
  exact ⟨hn',zeroProjection_isSector s q p _,flip_sector s q _,hpn⟩

end Hubbard.Sector

module

public import Hubbard.FiniteContact
public import Hubbard.LineBulkDensity
public import Hubbard.ChainEmbedding

/-!
# The open-chain contact term per site

Embed the bonds at coordinates 1 through L, assigning zero to the missing
bond at the last site. The error at each anchor decays with its distance
from the ends, so its average vanishes along all physical lengths.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) {L N r : ℕ} {x : ℤ}

def bondAt (x : ℤ) : Family := fun n => bond annihilator (site n x) (site n (x+1))

theorem bondAt_mem {S : Set ℤ} (hx : x ∈ box L) (hy : x+1 ∈ box L)
    (hi : x ∈ S) (hj : x+1 ∈ S) : bondAt x L ∈ supp L S := by
  have u := hop_mem hx hi hy hj
  have v := hop_mem hy hj hx hi
  exact add_mem (add_mem (u .up) (u .down)) (add_mem (v .up) (v .down))

theorem bondAt_localAt (hx : x ∈ box r) (hy : x+1 ∈ box r) : LocalAt r (bondAt x) where
  mem _ hn := bondAt_mem (box_mono hn hx) (box_mono hn hy) hx hy
  same _ hn _ hm := same_bond hm (box_mono hn hx) (box_mono hn hy)

theorem bondAt_local (x : ℤ) : Local (bondAt x) :=
  ⟨x.natAbs+1, bondAt_localAt (by rw [mem_box]; omega) (by rw [mem_box]; omega)⟩

theorem omega_bondAt (x : ℤ) : omega p (bondAt x) = state p (bond annihilate 0 1) := by
  let n := x.natAbs + 1
  have hx : x ∈ box n := by rw [mem_box]; unfold n; omega
  have hy : x+1 ∈ box n := by rw [mem_box]; unfold n; omega
  have he : boxEmbed n (bondAt x n) = ofQuasi (bondAt_local x).quasi :=
    (bondAt_localAt hx hy).boxEmbed_eq le_rfl
  rw [← state_ofQuasi p (bondAt_local x).quasi, ← he, ← state_translate p x (bond annihilate 0 1)]
  simp only [bondAt, bond, hop, map_add, map_mul, map_star, boxEmbed_site hx,
    boxEmbed_site hy, translate_annihilate, zero_add, add_comm (1:ℤ) x]

theorem bulk_bond_error (ha : 1 + (N:ℤ) ≤ x) (hb : x+1+N ≤ L) :
    ‖expect p L (openSites L) (bondAt x L) - state p (bond annihilate 0 1)‖ ≤
      48 * rate p ^ N := by
  let r := L-N
  have hx : x ∈ box r := by rw [mem_box]; unfold r; omega
  have hy : x+1 ∈ box r := by rw [mem_box]; unfold r; omega
  have h := bulk_expect_error p (N := N) (L := L) (bondAt_localAt hx hy)
    (by unfold r; omega)
    (bondAt_mem (by rw [mem_box]; omega) (by rw [mem_box]; omega)
      (Set.mem_Icc.mpr (by unfold r; omega)) (Set.mem_Icc.mpr (by unfold r; omega)))
    (by unfold r; omega)
  rw [omega_bondAt] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (rate_pos p).le _))
  unfold bondAt
  linarith [norm_bond (site r x) (site r (x+1))]

/-- The last site of an open interval carries no outgoing bond. -/
def openBondAt (L : ℕ) (x : ℤ) : Mat L :=
  if x+1 ∈ box L then bondAt x L else 0

theorem openBondAt_error (i : Fin L) :
    ‖expect p L (openSites L) (openBondAt L (openPos i)) - state p (bond annihilate 0 1)‖ ≤
      48 * rate p ^ (edgeDist i - 1) := by
  unfold openBondAt
  split
  · next hi =>
    rw [mem_box, openPos] at hi
    apply bulk_bond_error <;> unfold openPos edgeDist <;> omega
  · next hi =>
    have hz : edgeDist i - 1 = 0 := by
      rw [mem_box, openPos] at hi
      unfold edgeDist
      omega
    have h₀ := norm_expect_le p L (openSites L) 0
    rw [norm_zero] at h₀
    have h₁ : ‖omega p (bondAt 0)‖ ≤ 4 :=
      le_of_tendsto ((bondAt_local 0).tendsto p).norm (Eventually.of_forall fun n =>
        (norm_expect_le p n (box n) _).trans (norm_bond _ _))
    rw [hz, pow_zero, mul_one, ← omega_bondAt p 0]
    exact (norm_sub_le _ _).trans (by linarith)

theorem openBond_sum (L : ℕ) :
    openExpect p (∑ e ∈ Chain.openBonds L, bond annihilator e.1 e.2) =
      ∑ i : Fin L, expect p L (openSites L) (openBondAt L (openPos i)) := by
  have hm : OpenMatches (∑ e ∈ Chain.openBonds L, bond annihilator e.1 e.2)
      (∑ e ∈ Chain.openBonds L, bond (openGen L) e.1 e.2) := by
    apply Matches.sum
    rintro ⟨a,b⟩ _
    exact ((openMatch_hop a b .up).add (openMatch_hop a b .down)).add
      ((openMatch_hop b a .up).add (openMatch_hop b a .down))
  rw [openMatch_expect p hm, ← sum_openH_bonds, ← sum_openPos]
  simp only [openBondAt, bondAt, expect, Thermal.gibbs, Finset.mul_sum, Matrix.trace_sum,
    Finset.sum_div]

theorem openBond_limit :
    Tendsto (fun L : ℕ =>
      openExpect p (∑ e ∈ Chain.openBonds L, bond annihilator e.1 e.2) / L)
      atTop (𝓝 (state p (bond annihilate 0 1))) := by
  let E := fun k : ℕ => 48 * rate p ^ (k-1)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, Function.comp_def, mul_zero] using
      ((rate_tendsto p).comp (tendsto_sub_atTop_nat 1)).const_mul 48
  have ht := hE.cesaro_smul.const_mul 2
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hn : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hpos (k : ℕ) : 0 ≤ E k := mul_nonneg (by norm_num) (pow_nonneg (rate_pos p).le _)
  have he (i : Fin L) : E (edgeDist i) ≤ E i.val + E (L-1-i.val) := by
    rcases le_total i.val (L-1-i.val) with hi | hi
    · rw [edgeDist, min_eq_left hi]; exact le_add_of_nonneg_right (hpos _)
    · rw [edgeDist, min_eq_right hi]; exact le_add_of_nonneg_left (hpos _)
  have hc : (L:ℂ) * state p (bond annihilate 0 1) =
      ∑ _ : Fin L, state p (bond annihilate 0 1) := by simp
  rw [openBond_sum, div_sub' hn, hc, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    smul_eq_mul]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => (openBondAt_error p i).trans (he i))) (Nat.cast_nonneg L)).trans ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range E,
    Fin.sum_univ_eq_sum_range (fun k => E (L-1-k)), Finset.sum_range_reflect]
  exact le_of_eq (by ring)

/-- The open-chain contact term per site, for either channel and all lengths. -/
theorem currentDuhamel_contact_limit (q : Channel) (hβ : 0 < p.β) :
    Tendsto (fun L : ℕ => (p.β : ℂ) * Chain.currentDuhamel L q p.β p.U p.μ p.h / L)
      atTop (𝓝 ((1/4 : ℂ) * state p (bond annihilate 0 1))) := by
  refine ((openBond_limit p).const_mul (1/4 : ℂ)).congr fun L => ?_
  rw [Chain.currentDuhamel_contact L q hβ, openExpect, mul_div_assoc]

end Hubbard.Line

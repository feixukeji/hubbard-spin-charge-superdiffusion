module

public import Hubbard.LineCumulantLow
public import Hubbard.LineTruncations

/-!
# Spatially summable factorization errors

For each pair displacement the error has an independent geometric
majorant in the translation variable, even for a support radius
proportional to the separation. This proves the spatial part of the
factorization before performing Fourier inversion.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace

variable (p : Model) {R : ℕ} {r r' z : ℤ} {A B C D : ChainAlg}

/-- The shared ratio for the gap bound and the real-time truncation. -/
def bandRate : ℝ := Real.exp (max (-1) (Real.log (rate p)) / 192)

theorem bandRate_pos : 0 < bandRate p := Real.exp_pos _

theorem bandRate_lt_one : bandRate p < 1 := by
  rw [bandRate, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos
    (max_lt (by norm_num) (Real.log_neg (rate_pos p) (rate_lt_one p))) (by norm_num)

theorem rate_le_bandRate (s : ℕ) : rate p ^ s ≤ bandRate p ^ (192*s) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (rate_pos p).le
  rw [bandRate, ← Real.exp_nat_mul, ← Real.log_le_log_iff (rate_pos p) (Real.exp_pos _),
    Real.log_exp, Nat.cast_ofNat]
  linarith [le_max_right (-1 : ℝ) (Real.log (rate p))]

theorem gap_le_bandRate {j m n : ℕ} (hj : j = 3 ∨ j = 4)
    (hg : 16*R+8 ≤ max m n) :
    rate p ^ (max m n / j - 2*R) ≤ bandRate p ^ m * bandRate p ^ n := by
  rw [← pow_add]
  exact (rate_le_bandRate p _).trans
    (pow_le_pow_of_le_one (bandRate_pos p).le (bandRate_lt_one p).le
      (by rcases hj with rfl|rfl <;> omega))

def bandMass : ℝ := (1-bandRate p)⁻¹ + (1-bandRate p)⁻¹ - 1

theorem hasSum_bandRate :
    HasSum (fun x : ℤ => bandRate p ^ x.natAbs) (bandMass p) := by
  have hgeom := hasSum_geometric_of_lt_one (bandRate_pos p).le (bandRate_lt_one p)
  have h₁ : HasSum (fun n : ℕ => bandRate p ^ (n:ℤ).natAbs) (1-bandRate p)⁻¹ := by
    simpa using hgeom
  have h₂ : HasSum (fun n : ℕ => bandRate p ^ (-(n:ℤ)).natAbs) (1-bandRate p)⁻¹ := by
    simpa using hgeom
  simpa only [bandMass,Int.natAbs_zero,pow_zero] using
    HasSum.of_nat_of_neg (f := fun x : ℤ => bandRate p ^ x.natAbs) h₁ h₂

theorem bandMass_pos : 0 < bandMass p := by
  have h : 1 ≤ (1-bandRate p)⁻¹ := by
    rw [← one_div,le_div_iff₀ (sub_pos.mpr (bandRate_lt_one p))]
    linarith [bandRate_pos p]
  unfold bandMass
  linarith

theorem band_sum {f : ℤ → ℂ} {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * M) :
    Summable f ∧ (∑' z : ℤ, ‖f z‖) ≤ bandRate p ^ r.natAbs * bandMass p * M := by
  have hs := ((hasSum_bandRate p).mul_left (bandRate p ^ r.natAbs)).mul_right M
  have ht := Summable.of_norm_bounded hs.summable h
  exact ⟨ht, (ht.norm.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq⟩

theorem pairAt_four_max (ha : A ∈ evenAlg annihilate (around 0 R))
    (hb : B ∈ alg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (hd : D ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) (hd0 : state p D = 0)
    (hs : (0 ≤ r ∧ 0 ≤ r') ∨ (r ≤ 0 ∧ r' ≤ 0))
    (z : ℤ) (hg : 16*R+8 ≤ max r.natAbs z.natAbs) :
    ‖pairAt p (A * translate r B) (C * translate r' D) z -
      pairAt p A C z * pairAt p B D (z+r'-r)‖ ≤
      bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (772 * ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) := by
  have hb' : translate r (star B) ∈ alg annihilate (around r R) := by
    refine translate_mem_alg r (star_mem hb) fun i hi => ?_
    simp only [around, Set.mem_Icc] at hi ⊢
    omega
  have hc' := translate_even_around z hc
  have hd' := translate_even_around (z+r') hd
  rw [zero_add] at hc' hd'
  have h := four_factor p hb' (star_mem ha) hc' hd'
    (by rw [state_translate,state_star,hb0,star_zero]) (by rw [state_star,ha0,star_zero])
    (by rw [state_translate,hc0]) (by rw [state_translate,hd0]) hs
  have he : state p (translate r (star B) * translate (z+r') D) = pairAt p B D (z+r'-r) := by
    simpa only [pairAt,chainCov,state_translate,state_star,hb0,star_zero,zero_mul,sub_zero] using
      chainCov_translate_pair p (star B) D r (z+r')
  have hf : state p (star A * translate z C) = pairAt p A C z := by
    simp only [pairAt,chainCov,state_star,ha0,star_zero,zero_mul,sub_zero]
  rw [he,hf,mul_comm (pairAt p B D _),norm_translate,norm_star,norm_star,norm_translate,
    norm_translate,mul_right_comm 772] at h
  rw [pairAt,star_mul, ← map_star, map_mul, ← translate_add_apply, add_comm r' z]
  exact h.trans (mul_le_mul_of_nonneg_right
    (gap_le_bandRate p (Or.inr rfl) hg) (by positivity))

theorem pairAt_four (ha : A ∈ evenAlg annihilate (around 0 R))
    (hb : B ∈ alg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (hd : D ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) (hd0 : state p D = 0)
    (hs : (0 ≤ r ∧ 0 ≤ r') ∨ (r ≤ 0 ∧ r' ≤ 0))
    (hg : 16*R+8 ≤ r.natAbs) (z : ℤ) :
    ‖pairAt p (A * translate r B) (C * translate r' D) z -
      pairAt p A C z * pairAt p B D (z+r'-r)‖ ≤
      bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (772 * ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) :=
  pairAt_four_max p ha hb hc hd ha0 hb0 hc0 hd0 hs z (hg.trans (le_max_left ..))

/-- Absolute error after summing over all translations, before Fourier inversion. -/
theorem four_factor_sum (ha : A ∈ evenAlg annihilate (around 0 R))
    (hb : B ∈ alg annihilate (around 0 R))
    (hc : C ∈ evenAlg annihilate (around 0 R))
    (hd : D ∈ evenAlg annihilate (around 0 R))
    (ha0 : state p A = 0) (hb0 : state p B = 0) (hc0 : state p C = 0) (hd0 : state p D = 0)
    (hs : (0 ≤ r ∧ 0 ≤ r') ∨ (r ≤ 0 ∧ r' ≤ 0)) (hg : 16*R+8 ≤ r.natAbs) :
    let f := fun z => pairAt p (A * translate r B) (C * translate r' D) z -
      pairAt p A C z * pairAt p B D (z+r'-r)
    Summable f ∧ (∑' z : ℤ, ‖f z‖) ≤
      bandRate p ^ r.natAbs * bandMass p * (772 * ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) :=
  band_sum p (pairAt_four p ha hb hc hd ha0 hb0 hc0 hd0 hs hg)

end Hubbard.Line

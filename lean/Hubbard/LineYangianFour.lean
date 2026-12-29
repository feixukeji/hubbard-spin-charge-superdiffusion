module

public import Hubbard.LineYangianLimit

/-!
# Four-point estimate for the Yangian spin term

Two positive pair lengths give exponential decay in the difference of
their lengths. This bound includes intersecting supports, repeated sites,
both transverse spin components and all translations.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace Spin Yangian

variable (p : Model) {m n : ℕ}

/-- Uniform loss for short distances and support of radius one. -/
def crossCost : ℝ := 776 / bandRate p ^ 48

theorem crossCost_pos : 0 < crossCost p := by
  have h := bandRate_pos p
  unfold crossCost
  positivity

theorem short_gap_le (s u v : ℕ) (h : u+v ≤ 192*s+48) :
    rate p ^ s ≤ (bandRate p ^ u * bandRate p ^ v) / bandRate p ^ 48 := by
  have hp := bandRate_pos p
  rw [le_div_iff₀ (by positivity), ← pow_add]
  exact (mul_le_mul_of_nonneg_right (rate_le_bandRate p s)
    (by positivity : 0 ≤ bandRate p ^ 48)).trans
      (by rw [← pow_add]; exact pow_le_pow_of_le_one hp.le (bandRate_lt_one p).le h)

/-- Product of two transverse spins, with the order kept at distance zero. -/
def ladderPair (m : ℕ) (s : Spin) : ChainAlg :=
  S annihilate 0 s * S annihilate m (opp s)

theorem ladder_pairAt (h : n ≤ m) (s t : Spin) (z : ℤ) :
    ‖pairAt p (ladderPair m s) (ladderPair n t) z‖ ≤
      bandRate p ^ ((m:ℤ)-n).natAbs * bandRate p ^ z.natAbs * crossCost p := by
  let A := star (S annihilate m (opp s))
  let B := star (S annihilate 0 s)
  let C := S annihilate z t
  let D := S annihilate (z+n) (opp t)
  have ha : A ∈ alg annihilate (around m 1) := evenAlg_le (star_mem (S_even _ _))
  have hb : B ∈ evenAlg annihilate (around 0 1) := star_mem (S_even _ _)
  have hc : C ∈ evenAlg annihilate (around z 1) := S_even _ _
  have hd : D ∈ evenAlg annihilate (around (z+n) 1) := S_even _ _
  have ha0 : state p A = 0 := by unfold A; rw [state_star,state_S,star_zero]
  have hb0 : state p B = 0 := by unfold B; rw [state_star,state_S,star_zero]
  have ha' : ‖A‖ ≤ 1 := by unfold A; rw [norm_star]; exact norm_S_le ..
  have hb' : ‖B‖ ≤ 1 := by unfold B; rw [norm_star]; exact norm_S_le ..
  have hc' : ‖C‖ ≤ 1 := norm_S_le ..
  have hd' : ‖D‖ ≤ 1 := norm_S_le ..
  have hp := bandRate_pos p
  let W := (bandRate p ^ ((m:ℤ)-n).natAbs * bandRate p ^ z.natAbs) / bandRate p ^ 48
  have hw : 0 ≤ W := by unfold W; positivity
  have h₁ : ‖chainCov p (A*B) (C*D) - state p (A*D)*state p (B*C)‖ ≤ W * 772 := by
    have hq : rate p ^ (max (m:ℤ).natAbs z.natAbs / 4 - 2*1) ≤ W :=
      short_gap_le p _ _ _ (by omega)
    refine (four_factor p ha hb hc hd ha0 hb0 (state_S ..) (state_S ..)
      (Or.inl ⟨by omega,by omega⟩)).trans (mul_le_mul hq ?_ (by positivity) hw)
    exact ((mul_le_of_le_one_right (by positivity) hd').trans
      (mul_le_of_le_one_right (by positivity) hc')).trans
        ((mul_le_of_le_one_right (by positivity) hb').trans
          (mul_le_of_le_one_right (by positivity) ha'))
  have h₂ : ‖state p (A*D)*state p (B*C)‖ ≤ W * 4 := by
    have hq : rate p ^ (((z+n-m).natAbs - 2*1) + ((z-0).natAbs - 2*1)) ≤ W :=
      short_gap_le p _ _ _ (by omega)
    have hx := norm_mul_le_of_le (two_point p ha (evenAlg_le hd) ha0)
      (two_point p (evenAlg_le hb) (evenAlg_le hc) hb0)
    rw [mul_mul_mul_comm,← pow_add] at hx
    refine hx.trans (mul_le_mul hq ?_ (by positivity) hw)
    have h₃ : 2*‖A‖*‖D‖ ≤ 2 :=
      (mul_le_of_le_one_right (by positivity) hd').trans (mul_le_of_le_one_right (by norm_num) ha')
    have h₄ : 2*‖B‖*‖C‖ ≤ 2 :=
      (mul_le_of_le_one_right (by positivity) hc').trans (mul_le_of_le_one_right (by norm_num) hb')
    exact (mul_le_mul h₃ h₄ (by positivity) (by norm_num)).trans_eq (by norm_num)
  have he : pairAt p (ladderPair m s) (ladderPair n t) z = chainCov p (A*B) (C*D) := by
    rw [pairAt,ladderPair,ladderPair,star_mul,map_mul (translate z),translate_S,
      translate_S,zero_add,add_comm (n:ℤ) z]
  rw [he]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)).trans_eq
    (by unfold crossCost W; ring)

theorem pairAt_COp (h : n ≤ m) (z : ℤ) :
    ‖pairAt p (COp 0 m) (COp 0 n) z‖ ≤
      bandRate p ^ ((m:ℤ)-n).natAbs * bandRate p ^ z.natAbs * crossCost p := by
  let M := bandRate p ^ ((m:ℤ)-n).natAbs * bandRate p ^ z.natAbs * crossCost p
  have he (i : ℕ) : COp 0 i = (Complex.I / 2) • (ladderPair i up - ladderPair i down) := by
    rw [COp_eq]
    rfl
  have hsub (A B C : ChainAlg) :
      pairAt p A (B-C) z = pairAt p A B z - pairAt p A C z := by
    rw [eq_sub_iff_add_eq, ← pairAt_add_right,sub_add_cancel]
  have hsub' (A B C : ChainAlg) :
      pairAt p (A-B) C z = pairAt p A C z - pairAt p B C z := by
    rw [eq_sub_iff_add_eq, ← pairAt_add_left,sub_add_cancel]
  have hh (s : Spin) : ‖pairAt p (ladderPair m s) (COp 0 n) z‖ ≤ M := by
    rw [he,pairAt_smul_right,hsub,norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (ladder_pairAt p h s up z) (ladder_pairAt p h s down z)))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by unfold M; ring)
  rw [he m,pairAt_smul_left,hsub',norm_mul,norm_star,norm_div,Complex.norm_I,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hh up) (hh down)))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by unfold M; ring)

theorem yangianC_pair (m n : ℕ) :
    ‖inner ℂ (yangianC p m) (yangianC p n)‖ ≤
      bandRate p ^ ((m:ℤ)-n).natAbs * bandMass p * crossCost p := by
  have h {i j : ℕ} (hij : j ≤ i) :
      ‖inner ℂ (yangianC p i) (yangianC p j)‖ ≤
        bandRate p ^ ((i:ℤ)-j).natAbs * bandMass p * crossCost p := by
    obtain ⟨hs,hh⟩ := band_sum p (pairAt_COp p hij)
    rw [yangianC,yangianC,inner_vector]
    refine (norm_tsum_le_tsum_norm (summable_phase_mul 0 hs).norm).trans ?_
    simpa only [norm_mul,norm_phase,one_mul] using hh
  rcases le_total n m with h'|h'
  · exact h h'
  · rw [norm_inner_symm,show ((m:ℤ)-n).natAbs = ((n:ℤ)-m).natAbs by omega]
    exact h h'

end Hubbard.Line
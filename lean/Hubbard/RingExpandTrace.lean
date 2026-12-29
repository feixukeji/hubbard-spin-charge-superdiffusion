module

public import Hubbard.RingLetters

/-!
# Physical word expansions, uniform in the interval and origin

The bound counts degrees, widths and the two auxiliary indices. All
choices of positions are kept inside one word sum for each such choice.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open AuxConvolution AuxTile AuxRebuild Line Line.RingMarked Fock Finset

variable (p : Model) {n k : ℕ} [NeZero n]

theorem active (a : Fin (2*n)) (l : ℕ) (hk : 0 < k) (i j : Fin 2) :
    tiled annihilator p.U a l (2*n) k i j =
      ∑ d ∈ orders k, ∑ w ∈ range 7, ∑ u : Fin 2, ∑ x : Fin (2*n),
        if l ≤ x.val ∧ x.val+w ≤ 2*n then
          tile annihilator p.U (a+x) 0 w d i u *
            tiled annihilator p.U a (x.val+w) (2*n) (k-d) u j else 0 := by
  have h := read_car (car_chain (2*n)) a
  rw [tiled,positive_start p.U h l hk]
  simp only [Matrix.sum_apply]
  refine sum_congr rfl fun d _ => sum_congr rfl fun w _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split
  · next he =>
      have ht := coherent_tile annihilator p.U a x.val w he.2
      rw [Fin.cast_val_eq_self] at ht
      unfold tile at ht
      simp only [ht,Matrix.mul_apply,tile]
  · simp

private theorem budget {s : Finset ℕ} (hs : s.card ≤ 6) (hk : 0 < k)
    {a : ℝ} (ha : a ≤ 4) :
    (s.card:ℝ) * (7 * (a * 200^(k-1))) ≤ 200^k := by
  have hb : (s.card:ℝ) ≤ 6 := by exact_mod_cast hs
  conv_rhs => rw [← Nat.sub_add_cancel hk,pow_succ]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (s.card:ℝ)*7)).trans
      (by linarith)) (by positivity) |>.trans_eq (mul_comm _ _)

private theorem factor_scale (n k d : ℕ) (hd : d ≤ k) :
    scale n d * scale n (k-d) = scale n k := by
  rw [← scale_add,Nat.add_sub_of_le hd]

theorem tiled_expansion (hh : p.h = 0) (hn : 6 ≤ n) (k : ℕ)
    {ι : Type} (a : ι → Fin (2*n)) (l : ι → ℕ) (i j : Fin 2) :
    Expansion p (bound p) false k (200^k) (fun b =>
      scale n k • tiled annihilator p.U (a b) (l b) (2*n) k i j) := by
  induction k using Nat.strong_induction_on generalizing ι i j with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · have hc := Expansion.constant (n := n) (p := p) (B := bound p)
        (fun _ : ι => if i = j then 1 else 0) (by intro b; split <;> simp)
      rw [pow_zero]
      refine hc.congr fun b => ?_
      rw [tiled,rebuild_zero p.U (read_car (car_chain _) _)]
      by_cases hij : i = j <;> simp [scale,Matrix.one_apply,hij]
    simp_rw [active p _ _ hk,Finset.smul_sum]
    refine Expansion.mono (c := (orders k).card * ((range 7).card *
      ((univ : Finset (Fin 2)).card * (200:ℝ)^(k-1)))) (d := k) ?_ le_rfl ?_
    · refine Expansion.sum _ _ fun d hd => Expansion.sum _ _ fun w hw =>
        Expansion.sum _ _ fun u _ => ?_
      obtain ⟨hd₁,hd₂,_⟩ := mem_orders.mp hd
      have h := ih (k-d) (by omega) (ι := ι × Fin (2*n)) (fun b => a b.1)
        (fun b => b.2.val+w) u j
      have hx := entry_letter p hh hn (m := false) (k := k)
        (mem_filter.mpr ⟨hd,by simp⟩) hw i u
      let W := fun (b : ι) (x : Fin (2*n)) =>
        if l b ≤ x.val ∧ x.val+w ≤ 2*n then (1:ℂ) else 0
      have hp := h.front hx (fun b => a b - (n:Fin (2*n))) W (by intro b x; unfold W; split <;> simp)
      refine (hp.mono (Nat.add_sub_of_le hd₂).le
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 200) (by omega : k-d ≤ k-1))).congr ?_
      intro b
      rw [Finset.smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [entry_shift]
      unfold W
      split
      · rw [one_smul,mul_smul_comm,smul_smul,factor_scale _ _ _ hd₂]
        rfl
      · rw [zero_smul,smul_zero,smul_zero]
    · simpa only [card_range,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        budget (orders_card k) hk (by norm_num : (2:ℝ) ≤ 4)

theorem head_expansion (hh : p.h = 0) (hn : 6 ≤ n) (m : Bool) (hk : 0 < k) :
    Expansion p (bound p) m k (200^k) (fun _ : Unit =>
      scale n k • headSum (L := 2*n) annihilator p.U p.μ m k) := by
  simp only [headSum,Finset.smul_sum]
  refine Expansion.mono (c := (headOrders m k).card * ((range 7).card *
    ((univ : Finset (Fin 2)).card * ((univ : Finset (Fin 2)).card *
      (200:ℝ)^(k-1))))) (d := k) ?_ le_rfl ?_
  · refine Expansion.sum _ _ fun d hd => Expansion.sum _ _ fun w hw =>
      Expansion.sum _ _ fun i _ => Expansion.sum _ _ fun j _ => ?_
    obtain ⟨hd₁,hd₂,_⟩ := mem_orders.mp (mem_filter.mp hd).1
    have h := tiled_expansion p hh hn (k-d) (ι := Unit × Fin (2*n)) Prod.snd (fun _ => w) j i
    have hp := h.front (entry_letter p hh hn hd hw i j)
      (fun _ => 0 - (n:Fin (2*n))) (fun _ _ => headWeight m k d) (fun _ _ => headWeight_le hd)
    rw [Bool.or_false] at hp
    refine (hp.mono (Nat.add_sub_of_le hd₂).le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 200) (by omega : k-d ≤ k-1))).congr ?_
    intro b
    rw [Finset.smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [entry_shift,zero_add,mul_smul_comm,smul_comm (headWeight ..),smul_smul,factor_scale _ _ _ hd₂]
  · simp only [card_range,card_univ,Fintype.card_fin,Nat.cast_ofNat,← mul_assoc]
    have h := budget (headOrders_card m k) hk (by norm_num : (2:ℝ)*2 ≤ 4)
    simpa only [← mul_assoc] using h

end Hubbard.RingSeries

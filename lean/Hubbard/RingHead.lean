module

public import Hubbard.RingSkip

/-! # Common indexing of a trace coefficient and its derivative -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxConvolution AuxTile AuxSplit AuxRebuild Finset

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U μ : ℝ)

def headOrders (m : Bool) (k : ℕ) := (orders k).filter fun i => m = true → 4 ≤ i

theorem headOrders_card (m : Bool) (k : ℕ) : (headOrders m k).card ≤ 6 :=
  (card_filter_le _ _).trans (orders_card _)

def headMatrix (m : Bool) : Family L A :=
  if m then correctedIns c U μ else tile c U

def headWeight (m : Bool) (k d : ℕ) : ℂ := if m then 1 else (k:ℂ)⁻¹ * d

theorem headWeight_le {m : Bool} {k d : ℕ} (hd : d ∈ headOrders m k) :
    ‖headWeight m k d‖ ≤ 1 := by
  obtain ⟨h,h',_⟩ := mem_orders.mp (mem_filter.mp hd).1
  rw [headWeight]
  split
  · simp
  rw [norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast]
  exact (inv_mul_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr
    (by rw [mul_one]; exact_mod_cast h')

def headSum (m : Bool) (k : ℕ) : A :=
  ∑ d ∈ headOrders m k, ∑ w ∈ range 7, ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin L,
    headWeight m k d •
      (headMatrix c U μ m a 0 w d i j * tiled c U a w L (k-d) j i)

omit [NeZero L] in
theorem headSum_eq (m : Bool) (k : ℕ) :
    headSum c U μ m k =
      ∑ a : Fin L, ∑ d ∈ headOrders m k, ∑ w ∈ range 7, headWeight m k d •
        Matrix.trace (headMatrix c U μ m a 0 w d * tiled c U a w L (k-d)) := by
  rw [headSum,sum_comm (s := univ) (t := headOrders m k)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := univ) (t := range 7)]
  refine sum_congr rfl fun w _ => ?_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.smul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

variable {c}

omit [NeZero L] in
private theorem closed_sum (hL : 6 ≤ L) (P : Family L A) (k : ℕ)
    (hz : ∀ a w, w ≤ L → P a 0 w 0 = 0)
    (hs : ∀ a w d, w ≤ L → 6 < w ∨ 6 < d → P a 0 w d = 0) :
    close (times P (tiled c U)) k =
      ∑ a, ∑ d ∈ orders k, ∑ w ∈ range 7,
        Matrix.trace (P a 0 w d * tiled c U a w L (k-d)) := by
  refine sum_congr rfl fun a _ => ?_
  rw [times,product]
  have he (w : ℕ) (hw : w ∈ Icc 0 L) :
      conv (P a 0 w) (tiled c U a w L) k =
        ∑ d ∈ orders k, P a 0 w d * tiled c U a w L (k-d) := by
    have hw' := (mem_Icc.mp hw).2
    rw [conv,trim_degrees _ _ (fun d hd => by rw [hs a w d hw' (Or.inr hd),zero_mul]),
      hz a w hw',zero_mul,zero_add]
  rw [sum_congr rfl he,sum_comm,Matrix.trace_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Matrix.trace_sum]
  symm
  apply sum_subset
  · intro w h
    rw [mem_range] at h
    rw [mem_Icc]; omega
  · intro w h hn
    rw [mem_range] at hn
    rw [hs a w d (mem_Icc.mp h).2 (by omega),zero_mul,Matrix.trace_zero]

variable [StarModule ℂ A]

theorem head_false (hc : CAR c) (hL : 6 ≤ L) {k : ℕ} (hk : 0 < k) :
    headSum c U μ false k = ringTrace c U k := by
  let P : Family L A := fun a => degree (tile c U a)
  have hz (a : Fin L) (w : ℕ) (_ : w ≤ L) : P a 0 w 0 = 0 := zero_smul _ _
  have hs (a : Fin L) (w d : ℕ) (_ : w ≤ L) (h : 6 < w ∨ 6 < d) : P a 0 w d = 0 := by
    simp only [P,degree,tile,AuxInsertion.tile_short U (read_car hc a) _ 0 w d (by omega),
      smul_zero]
  rw [headSum_eq,degree_trace U hc hk,closed_sum U hL P k hz hs]
  simp only [P,headOrders,headWeight,headMatrix,Bool.false_eq_true,false_implies,
    filter_true,ite_false,degree,smul_mul_assoc,Matrix.trace_smul,Finset.smul_sum,
    mul_smul,Nat.cast_smul_eq_nsmul]

theorem head_true (hc : CAR c) (hu : U ≠ 0) (hL : 6 ≤ L) (k : ℕ) :
    headSum c U μ true k = close (times (correctedIns c U μ) (tiled c U)) k := by
  have hz (a : Fin L) (w : ℕ) (hw : w ≤ L) (d : ℕ) (hd : d ≤ 3) :
      correctedIns c U μ a 0 w d = 0 :=
    residual_zero μ (read_car hc a) hu (Nat.zero_le _) hw hd
  have hs (a : Fin L) (w d : ℕ) (hw : w ≤ L) (h : 6 < w ∨ 6 < d) :
      correctedIns c U μ a 0 w d = 0 :=
    AuxInsertion.residual_support U μ (read_car hc a) (Nat.zero_le _) hw (by omega)
  rw [headSum_eq,closed_sum U hL _ k (fun a w hw => hz a w hw 0 (by decide)) hs]
  simp only [headOrders,headWeight,headMatrix,ite_true,one_smul]
  refine sum_congr rfl fun a _ => sum_subset (filter_subset _ _) ?_
  intro d hd hn
  have hd' : d ≤ 3 := by
    by_contra! h
    exact hn (mem_filter.mpr ⟨hd,fun _ => h⟩)
  refine sum_eq_zero fun w hw => ?_
  rw [hz a w (by have := mem_range.mp hw; omega) d hd',zero_mul,Matrix.trace_zero]

end Hubbard.RingSeries

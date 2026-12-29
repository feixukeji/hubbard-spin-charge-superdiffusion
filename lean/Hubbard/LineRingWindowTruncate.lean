module

public import Hubbard.LineRingWindowBonds

/-!
# A common internal dynamics for the ring and the line

The current based at zero is evolved backwards and the translated current
is kept fixed. The resulting truncation has support in [-r,r+1] in both
representations, independently of where the second bond is placed.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

open LR
variable {n r N : ℕ} {x : ℤ} (p : Model) (q : Channel)

theorem segment_localAt {a b : ℤ} (hs : Set.Icc a b ⊆ (box r : Set ℤ)) :
    LocalAt r (fun n => segment p n a b) := by
  refine ⟨fun n _ => supp_mono hs (segment_mem p),?_⟩
  intro n hn m hm
  apply Matches.sub
  · apply Matches.sum
    intro i hi
    have he : i ∈ box n := box_mono hn (hs (Finset.mem_Icc.mp hi))
    rw [field,field,ite_eq_left he,ite_eq_left (box_mono hm he)]
    exact same_onsite hm he _ _ _
  · apply Matches.sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    have he : i ∈ box n := box_mono hn (hs ⟨hi.1,hi.2.le⟩)
    have he' : i+1 ∈ box n := box_mono hn (hs (by rw [Set.mem_Icc]; omega))
    rw [link,link,ite_eq_left ⟨he,he'⟩,ite_eq_left ⟨box_mono hm he,box_mono hm he'⟩]
    exact same_bond hm he he'

def trimmed (r : ℕ) (t : ℝ) : Family :=
  fun n => evolve (-t) (segment p n (0-r) (1+r)) (currentAt q 0 n)

def core (r : ℕ) (t : ℝ) := internal p (0-r) (1+r) (-t) (currentOp q 0)

theorem segment_width (r : ℕ) : Set.Icc ((0:ℤ)-r) (1+r) ⊆ (box (r+1) : Set ℤ) := by
  intro i hi
  simp only [Set.mem_Icc,Finset.mem_coe,mem_box] at hi ⊢
  omega

theorem trimmed_localAt (r : ℕ) (t : ℝ) : LocalAt (r+1) (trimmed p q r t) := by
  have he := segment_localAt p (segment_width r)
  have hx := currentAt_localAt q 0 (r := r+1) (by rw [mem_box]; omega) (by rw [mem_box]; omega)
  exact (((he.smul (Complex.I * ((-t:ℝ):ℂ))).exp).mul hx).mul
    (he.smul (-Complex.I * ((-t:ℝ):ℂ))).exp

theorem norm_trimmed (r n : ℕ) (t : ℝ) : ‖trimmed p q r t n‖ ≤ 2 := by
  rw [trimmed,norm_evolve_eq _ _ (segment_self p _ _ _)]
  exact norm_currentAt q _ _

theorem core_eq (r : ℕ) (t : ℝ) :
    ofQuasi (Local.quasi (show Local (trimmed p q r t) from ⟨_,trimmed_localAt p q r t⟩)) =
      core p q r t := by
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (r+1)).and
    (boxEmbed_internal p (currentAt_local q 0) (0-r) (1+r) (-t))).exists
  rw [← (trimmed_localAt p q r t).boxEmbed_eq hn]
  exact h

theorem core_mem (r : ℕ) (t : ℝ) :
    core p q r t ∈ alg annihilate (box (r+1) : Set ℤ) := by
  rw [← core_eq,← (trimmed_localAt p q r t).boxEmbed_eq le_rfl]
  exact boxEmbed_mem_alg ((trimmed_localAt p q r t).mem _ le_rfl)

theorem norm_core (r : ℕ) (t : ℝ) : ‖core p q r t‖ ≤ 2 := by
  rw [← core_eq,(trimmed_localAt p q r t).norm_ofQuasi_eq le_rfl]
  exact norm_trimmed p q _ _ _

def light (r : ℕ) (t : ℝ) := Real.exp (8 * Real.exp 1 * |t| - (r+1:ℝ))

theorem light_pos (r : ℕ) (t : ℝ) : 0 < light r t := Real.exp_pos _

theorem line_error (r : ℕ) (x : ℤ) (t : ℝ) :
    ‖currentCorr p q x t - state p (core p q r t * currentOp q x)‖ ≤ 4 * light r t := by
  rw [currentCorr,state_move_flow,← map_sub,← sub_mul]
  have h := lieb_robinson p (by omega) (currentOp_mem q 0) r (-t)
  rw [abs_neg] at h
  refine (norm_state_apply_le p _).trans ((norm_mul_le _ _).trans ?_)
  have h' := h.trans (mul_le_mul_of_nonneg_right (norm_currentOp q 0) (light_pos r t).le)
  exact (mul_le_mul h' (norm_currentOp q x) (norm_nonneg _) (by have := light_pos r t; positivity))
    |>.trans_eq (by unfold light; ring)

theorem line_tail (hg : r+2+N ≤ x.natAbs) (t : ℝ) :
    ‖currentCorr p q x t‖ ≤ 4 * light r t + 8 * rate p ^ N := by
  have hm : currentOp q 0 ∈ alg annihilate (box 1 : Set ℤ) := by
    refine alg_mono ?_ (currentOp_mem q 0)
    intro i hi
    simp only [Finset.mem_coe,mem_box,Set.mem_Icc] at hi ⊢
    omega
  have h := chainCov_translate_cluster p (core_mem p q r t) hm x N (Or.inr (by omega))
  rw [chainCov,translate_currentOp,zero_add,state_currentOp,mul_zero,sub_zero] at h
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (line_error p q r x t) (h.trans ?_))
  rw [mul_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (mul_le_mul_of_nonneg_left (norm_core p q r t) (by norm_num))
      (norm_currentOp q 0) (norm_nonneg _) (by norm_num)).trans (by norm_num))
    (pow_nonneg (rate_pos p).le _)

def seamMean (n : ℕ) (X : Mat n) := gibbs p.β (H p n (box n) + evenSeam p n) X

theorem seam_self (hn : 0 < n) :
    star (H p n (box n) + evenSeam p n) = H p n (box n) + evenSeam p n := by
  rw [star_add,H_self,(evenSeam_isSeam p hn).self]

theorem seamMean_sub (hn : 0 < n) (X Y : Mat n) :
    ‖seamMean p n X - seamMean p n Y‖ ≤ ‖X-Y‖ := by
  have h := norm_trace_div_le (boltzmann_posDef (seam_self p hn) p.β) (X-Y)
  rw [mul_sub,Matrix.trace_sub,sub_div] at h
  exact h

variable [NeZero n]

def displacement (n : ℕ) [NeZero n] (x : ℤ) (t : ℝ) :=
  corr p.β t (ringH p (2*n)) (bond q n 0) (bond q n x)

theorem displacement_eq (hn : 2 ≤ n) (x : ℤ) (t : ℝ) :
    displacement p q n x t =
      seamMean p n (evolve (-t) (H p n (box n) + evenSeam p n) (currentAt q 0 n) *
        lifted q n x) := by
  rw [displacement,ring_corr_even p (by omega) (bond_match q 0) (bond_match q x),
    lifted_eq q (x := 0) (by omega),seamMean,gibbs_evolve_product,neg_neg]
  rfl

theorem ring_error (hn : r+3 ≤ n) (x : ℤ) (t : ℝ) :
    ‖displacement p q n x t - seamMean p n (trimmed p q r t n * lifted q n x)‖ ≤
      4 * light r t := by
  have hx := currentAt_mem q 0 (n := n) (S := Set.Icc 0 1)
    (by rw [mem_box]; omega) (by rw [mem_box]; omega) (by simp) (by simp)
  have hb := evenSeam_isSeam p (n := n) (by omega)
  have h := truncation_exp p (by omega) hx r (seam_self p (by omega))
    (seam_agrees p hb (by omega) (by omega)) (-t)
  rw [abs_neg] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (norm_currentAt q _ _) (light_pos r t).le)
  rw [displacement_eq p q (by omega)]
  refine (seamMean_sub p (by omega) _ _).trans ?_
  rw [← sub_mul]
  refine (norm_mul_le _ _).trans ((mul_le_mul h' (norm_ringCurrent q _ _)
    (norm_nonneg _) (by have := light_pos r t; positivity)).trans_eq ?_)
  unfold light
  ring

end Hubbard.Line.RingWindow

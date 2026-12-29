module

public import Hubbard.YangianSum
public import Hubbard.LineModeShift

/-!
# Equation (dy) in the infinite-volume thermal Hilbert space

The derivative is a strong Hilbert-space derivative for every real
time. It is transported by the same dynamics as the physical current.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line

variable (p : Model)

theorem vector_JSOp (x y : ℤ) :
    vector p 0 (JSOp_mem p x y) = vector p 0 (JSOp_mem p 0 (y-x)) := by
  rw [← vector_translate_zero p (JSOp_mem p x y) (-x)]
  exact vector_congr p 0 _ _ (by rw [translate_JSOp, add_neg_cancel, sub_eq_add_neg])

theorem vector_KOp (x : ℤ) : vector p 0 (KOp_mem p x) = vector p 0 (KOp_mem p 0) := by
  rw [← vector_translate_zero p (KOp_mem p x) (-x)]
  exact vector_congr p 0 _ _ (by rw [translate_KOp, add_neg_cancel])

theorem dj_zero_mode :
    HasDerivAt (fun s => modeFlow p 0 s (lineCurrent p .spin 0))
      (-(p.U:ℂ) • yangianA p) 0 := by
  have h := mode_derivative_of_delta p (currentAt_local .spin 0)
    ((lineSpan p).sub_mem ((lineSpan p).sub_mem (KOp_mem p 0) (KOp_mem p (0-1)))
      ((lineSpan p).smul_mem _ (AOp_mem p 0))) (spinCurrentOp_delta p 0)
  rw [vector_sub p 0 ((lineSpan p).sub_mem (KOp_mem p 0) (KOp_mem p (0-1)))
    ((lineSpan p).smul_mem (p.U:ℂ) (AOp_mem p 0)),
    vector_sub p 0 (KOp_mem p 0) (KOp_mem p (0-1)), vector_smul p 0 (AOp_mem p 0),
    vector_KOp p (0-1), sub_self, zero_sub, ← neg_smul] at h
  rw [lineCurrent_at_zero]
  exact h

theorem dC_one_zero_mode (hf : p.h = 0) :
    HasDerivAt (fun s => modeFlow p 0 s (yangianC p 1)) (yangianB p 1 + yangianA p) 0 := by
  have h := mode_derivative_of_delta p (CAt_local 0 (0+1))
    ((lineSpan p).add_mem ((lineSpan p).add_mem (JSOp_mem p (0-1) (0+1))
      (JSOp_mem p (0+1) 0)) (AOp_mem p 0)) (COp_delta_one p 0 hf)
  rw [vector_add p 0 ((lineSpan p).add_mem (JSOp_mem p (0-1) (0+1))
    (JSOp_mem p (0+1) 0)) (AOp_mem p 0),
    vector_add p 0 (JSOp_mem p (0-1) (0+1)) (JSOp_mem p (0+1) 0),
    vector_JSOp p (0-1), vector_JSOp p (0+1)] at h
  norm_num [yangianC, yangianB, yangianA] at h ⊢
  exact h

theorem dC_far_zero_mode (hf : p.h = 0) {r : ℕ} (hr : 0 < r) :
    HasDerivAt (fun s => modeFlow p 0 s (yangianC p (r+1)))
      (yangianB p (r+1) - yangianB p r) 0 := by
  have h := mode_derivative_of_delta p (CAt_local 0 ((r:ℤ)+1))
    ((lineSpan p).sub_mem ((lineSpan p).add_mem (JSOp_mem p (0-1) ((r:ℤ)+1))
      (JSOp_mem p ((r:ℤ)+1) 0)) ((lineSpan p).add_mem (JSOp_mem p 0 ((r:ℤ)+1))
        (JSOp_mem p ((r:ℤ)+1-1) 0))) (COp_delta_far p _ _ hf (by omega))
  rw [vector_sub p 0 ((lineSpan p).add_mem (JSOp_mem p (0-1) ((r:ℤ)+1))
      (JSOp_mem p ((r:ℤ)+1) 0)) ((lineSpan p).add_mem (JSOp_mem p 0 ((r:ℤ)+1))
        (JSOp_mem p ((r:ℤ)+1-1) 0)),
    vector_add p 0 (JSOp_mem p (0-1) ((r:ℤ)+1)) (JSOp_mem p ((r:ℤ)+1) 0),
    vector_add p 0 (JSOp_mem p 0 ((r:ℤ)+1)) (JSOp_mem p ((r:ℤ)+1-1) 0),
    vector_JSOp p (0-1), vector_JSOp p ((r:ℤ)+1),
    vector_JSOp p ((r:ℤ)+1-1)] at h
  simp only [yangianC, yangianB, Nat.cast_add, Nat.cast_one, zero_sub, sub_neg_eq_add,
    add_sub_cancel_right] at h ⊢
  exact h

theorem dC_zero_mode (hf : p.h = 0) (i : ℕ) :
    HasDerivAt (fun s => modeFlow p 0 s (yangianC p (i+1))) (yangianDerivative p i) 0 := by
  by_cases hi : i = 0
  · subst i
    simpa only [yangianDerivative, ite_true, Nat.zero_add] using dC_one_zero_mode p hf
  · rw [yangianDerivative, ite_eq_right hi]
    exact dC_far_zero_mode p hf (Nat.pos_of_ne_zero hi)

/-- The physical spin current uses precisely this real isometry group. -/
def yangianFlow : CurrentFlow (lineCurrent p .spin) where
  U := modeFlowReal p 0
  zero := modeFlow_zero p 0
  add := modeFlow_add p 0
  current := fun t => by
    change lineCurrent p .spin t = modeFlow p 0 t (lineCurrent p .spin 0)
    simpa only [add_zero] using lineCurrent_shift p .spin t 0
  continuous := (lineCurrent_orbit p .spin).continuous

/-- The generator identity for any finite cutoff. -/
theorem dy_generator (hf : p.h = 0) (hU : p.U ≠ 0) (w : ℕ → ℂ)
    (m : ℕ) (hw : w (m+2) = 0) :
    (yangianFlow p).Generates (yangianY p w (m+1)) (yangianTail p w (m+1)) := by
  change HasDerivAt (fun s => modeFlow p 0 s (yangianY p w (m+1))) _ 0
  rw [← yangian_cancel p hU w m hw]
  simp only [yangianY, map_add, map_sum, map_smul]
  apply HasDerivAt.add
  · exact HasDerivAt.fun_sum fun i _ => (dC_zero_mode p hf i).const_smul (w (i+1))
  · exact (dj_zero_mode p).const_smul (w 1 / (p.U:ℂ))

/-- Infinite-volume (dy), with the two terms of each summand at the
displacements r+1 and -r from the left endpoint of the current bond. -/
theorem dy_line (hf : p.h = 0) (hU : p.U ≠ 0) (w : ℕ → ℂ)
    (m : ℕ) (hw : w (m+2) = 0) (t : ℝ) :
    HasDerivAt (fun s => modeFlow p 0 s (yangianY p w (m+1)))
      (modeFlow p 0 t (yangianTail p w (m+1))) t :=
  (dy_generator p hf hU w m hw).at_time t

theorem dy_line_integral (hf : p.h = 0) (hU : p.U ≠ 0) (w : ℕ → ℂ)
    (m : ℕ) (hw : w (m+2) = 0) (t : ℝ) :
    (∫ s in (0:ℝ)..t, modeFlow p 0 s (yangianTail p w (m+1))) =
      modeFlow p 0 t (yangianY p w (m+1)) - yangianY p w (m+1) :=
  (dy_generator p hf hU w m hw).integral_eq t

end Hubbard.Line

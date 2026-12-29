module

public import Hubbard.ChainCovariance
public import Hubbard.LineCorrelation
public import Hubbard.LineEntire
public import Hubbard.LineStateKMS
public import Hubbard.FiniteGreenKubo

/-!
# Local charges and oriented bond currents on the infinite Hubbard chain

The current is oriented from `x` to `x+1`. Its difference across a single site
is the microscopic generator of the site density. This also fixes the sign
of the infinite-volume Ward identity.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable (p : Model) (q : Channel) (x : ℤ) {n r : ℕ}

def currentAt : Family := fun n => current annihilator q (site n x) (site n (x+1))

theorem currentAt_mem {S : Set ℤ} (hx : x ∈ box n) (hy : x+1 ∈ box n)
    (hi : x ∈ S) (hj : x+1 ∈ S) : currentAt q x n ∈ supp n S := by
  have u (s : Spin) := (supp n S).smul_mem
    (sub_mem (hop_mem hx hi hy hj s) (hop_mem hy hj hx hi s)) (-Complex.I / 2)
  cases q
  · exact sub_mem (u .up) (u .down)
  · exact add_mem (u .up) (u .down)

theorem currentAt_localAt (hx : x ∈ box r) (hy : x+1 ∈ box r) : LocalAt r (currentAt q x) := by
  refine ⟨fun _ hn => currentAt_mem q x (box_mono hn hx) (box_mono hn hy) hx hy, ?_⟩
  intro n hn m hm
  have u (s : Spin) := ((same_hop hm (box_mono hn hx) (box_mono hn hy) s).sub
    (same_hop hm (box_mono hn hy) (box_mono hn hx) s)).smul (-Complex.I / 2)
  cases q
  · exact (u .up).sub (u .down)
  · exact (u .up).add (u .down)

theorem currentAt_local : Local (currentAt q x) :=
  ⟨x.natAbs+1, currentAt_localAt q x (by rw [mem_box]; omega) (by rw [mem_box]; omega)⟩

theorem currentAt_translates (a : ℤ) : Translates a (currentAt q x) (currentAt q (x+a)) := by
  unfold currentAt
  rw [show x+a+1 = x+1+a by omega]
  have u (s : Spin) := Translates.destroy a x s
  have v (s : Spin) := Translates.destroy a (x+1) s
  have w (s : Spin) := (((u s).adjoint.mul (v s)).sub
    ((v s).adjoint.mul (u s))).smul (-Complex.I / 2)
  cases q
  · exact (w .up).sub (w .down)
  · exact (w .up).add (w .down)

theorem currentAt_self (n : ℕ) : star (currentAt q x n) = currentAt q x n := by
  cases q <;> simp only [currentAt, current, star_spinCurrent, star_chargeCurrent]

theorem densityAt_self (n : ℕ) : star (densityAt q x n) = densityAt q x n := by
  cases q <;> simp only [densityAt, dens, density, charge, spinZ, num, hop, star_smul, star_sub,
    star_add, star_one, star_div₀, star_ofNat, star_mul, star_star]

theorem norm_currentAt (n : ℕ) : ‖currentAt q x n‖ ≤ 2 := by
  have u (s : Spin) : ‖flux annihilator (site n x) (site n (x+1)) s‖ ≤ 1 := by
    rw [flux, norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (norm_hop _ _ _) (norm_hop _ _ _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    norm_num
  cases q
  · exact (norm_sub_le _ _).trans ((add_le_add (u .up) (u .down)).trans (by norm_num))
  · exact (norm_add_le _ _).trans ((add_le_add (u .up) (u .down)).trans (by norm_num))

def densityOp : ChainAlg := ofQuasi (densityAt_local q x).quasi
def currentOp : ChainAlg := ofQuasi (currentAt_local q x).quasi

@[simp] theorem star_densityOp : star (densityOp q x) = densityOp q x := by
  rw [densityOp, ← ofQuasi_star]
  exact ofQuasi_congr _ _ (Eventually.of_forall (densityAt_self q x))

@[simp] theorem star_currentOp : star (currentOp q x) = currentOp q x := by
  rw [currentOp, ← ofQuasi_star]
  exact ofQuasi_congr _ _ (Eventually.of_forall (currentAt_self q x))

theorem norm_currentOp : ‖currentOp q x‖ ≤ 2 :=
  le_of_tendsto (currentAt_local q x).quasi.tendsto_norm_ofQuasi
    (Eventually.of_forall (norm_currentAt q x))

theorem norm_densityOp : ‖densityOp q x‖ ≤ 2 :=
  le_of_tendsto (densityAt_local q x).quasi.tendsto_norm_ofQuasi
    (Eventually.of_forall fun n => norm_dens n q x)

@[simp] theorem translate_currentOp (a : ℤ) :
    translate a (currentOp q x) = currentOp q (x+a) :=
  translate_ofQuasi (currentAt_translates q x a) (currentAt_local _ _) (currentAt_local _ _)

@[simp] theorem translate_densityOp (a : ℤ) :
    translate a (densityOp q x) = densityOp q (x+a) :=
  translate_ofQuasi (Translates.dens a x q) (densityAt_local _ _) (densityAt_local _ _)

/-- The physical two-current correlation, with no time ordering or symmetrisation. -/
def currentCorr (t : ℝ) : ℂ :=
  state p (currentOp q 0 * flow p t (currentOp q x))

theorem currentCorr_omega (t : ℝ) :
    currentCorr p q x t =
      omega p (currentAt q 0 * act p (Complex.I * t) (currentAt q x)) := by
  rw [currentCorr, currentOp, currentOp, flow_ofQuasi, ← ofQuasi_mul, state_ofQuasi]

theorem lineCorr_op (t : ℝ) :
    lineCorr p q x t = state p (densityOp q 0 * flow p t (densityOp q x)) := by
  rw [lineCorr_state, densityOp, densityOp, flow_ofQuasi]

theorem continuous_currentCorr : Continuous (currentCorr p q x) :=
  (state p).continuous.comp (continuous_const.mul (continuous_flow p (currentOp q x)))

theorem norm_currentCorr (t : ℝ) : ‖currentCorr p q x t‖ ≤ 4 := by
  refine (norm_state_apply_le p _).trans ((norm_mul_le _ _).trans ?_)
  rw [norm_flow]
  exact (mul_le_mul (norm_currentOp q _) (norm_currentOp q _)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem currentCorr_sub (y : ℤ) (t : ℝ) :
    state p (currentOp q x * flow p t (currentOp q y)) = currentCorr p q (y-x) t := by
  simpa only [currentCorr, translate_currentOp, zero_add, sub_add_cancel] using
    state_translate_mul_flow p x t (currentOp q 0) (currentOp q (y-x))

theorem lineCorr_sub (y : ℤ) (t : ℝ) :
    state p (densityOp q x * flow p t (densityOp q y)) = lineCorr p q (y-x) t := by
  simpa only [lineCorr_op, translate_densityOp, zero_add, sub_add_cancel] using
    state_translate_mul_flow p x t (densityOp q 0) (densityOp q (y-x))

end Hubbard.Line

module

public import Hubbard.RingMom
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Real polynomial budgets for the trace coefficients

Each term retains its ordered list of indices. In particular, repeated
words are kept as separate terms, so the total absolute coefficient mass
is multiplicative even when some coefficients have opposite signs.
The resulting list indexes a ring test by its positions.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceBudget
open MeasureTheory TraceBrownian
open Finset (univ)

abbrev Terms := List (ℝ × List ℕ)

def val (P : Terms) (x : ℕ → ℝ) := (P.map fun t => t.1 * (t.2.map x).prod).sum

def mass (P : Terms) := (P.map fun t => |t.1|).sum

def Valid (d : ℕ) (P : Terms) : Prop :=
  ∀ t ∈ P, (∀ i ∈ t.2, 0 < i) ∧ t.2.sum ≤ d

def const (c : ℝ) : Terms := [(c, [])]

def var (i : ℕ) : Terms := [(1, [i])]

def scale (c : ℝ) (P : Terms) : Terms := P.map fun t => (c * t.1, t.2)

def add (P Q : Terms) : Terms := P ++ Q

def mul (P Q : Terms) : Terms :=
  P.flatMap fun t => Q.map fun u => (t.1 * u.1, t.2 ++ u.2)

def power (P : Terms) : ℕ → Terms
  | 0 => const 1
  | n+1 => mul (power P n) P

def sum {ι : Type*} (s : Finset ι) (f : ι → Terms) : Terms := s.toList.flatMap f

private theorem flatMap_weight {ι : Type*} (l : List ι) (f : ι → Terms)
    (w : ℝ × List ℕ → ℝ) :
    ((l.flatMap f).map w).sum = (l.map fun i => ((f i).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

@[simp] theorem val_const (c : ℝ) (x : ℕ → ℝ) : val (const c) x = c := by simp [val, const]

@[simp] theorem val_var (i : ℕ) (x : ℕ → ℝ) : val (var i) x = x i := by simp [val, var]

@[simp] theorem val_scale (c : ℝ) (P : Terms) (x : ℕ → ℝ) : val (scale c P) x = c * val P x := by
  simp only [val, scale, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

@[simp] theorem val_add (P Q : Terms) (x : ℕ → ℝ) : val (add P Q) x = val P x + val Q x := by
  simp only [val, add, List.map_append, List.sum_append]

@[simp] theorem val_mul (P Q : Terms) (x : ℕ → ℝ) : val (mul P Q) x = val P x * val Q x := by
  unfold val mul
  rw [flatMap_weight, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, List.map_append, List.prod_append]
  ring

@[simp] theorem val_power (P : Terms) (n : ℕ) (x : ℕ → ℝ) : val (power P n) x = val P x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, val_mul, ih, pow_succ]

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → Terms) (x : ℕ → ℝ) :
    val (sum s f) x = ∑ i ∈ s, val (f i) x := by
  simp only [val, sum, flatMap_weight, Finset.sum_map_toList]

@[simp] theorem mass_const (c : ℝ) : mass (const c) = |c| := by simp [mass, const]

@[simp] theorem mass_var (i : ℕ) : mass (var i) = 1 := by simp [mass, var]

@[simp] theorem mass_scale (c : ℝ) (P : Terms) : mass (scale c P) = |c| * mass P := by
  simp only [mass, scale, List.map_map, Function.comp_def, abs_mul, List.sum_map_mul_left]

@[simp] theorem mass_add (P Q : Terms) : mass (add P Q) = mass P + mass Q := by
  simp only [mass, add, List.map_append, List.sum_append]

@[simp] theorem mass_mul (P Q : Terms) : mass (mul P Q) = mass P * mass Q := by
  simp only [mass, mul, flatMap_weight, List.map_map, Function.comp_def, abs_mul,
    List.sum_map_mul_left, List.sum_map_mul_right]

@[simp] theorem mass_power (P : Terms) (n : ℕ) : mass (power P n) = mass P ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, mass_mul, ih, pow_succ]

@[simp] theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → Terms) :
    mass (sum s f) = ∑ i ∈ s, mass (f i) := by
  simp only [mass, sum, flatMap_weight, Finset.sum_map_toList]

section Degree
variable {P Q : Terms} {d e : ℕ}

theorem Valid.mono (h : Valid d P) (hde : d ≤ e) : Valid e P :=
  fun t ht => ⟨(h t ht).1, (h t ht).2.trans hde⟩

theorem Valid.const (c : ℝ) : Valid 0 (const c) := by simp [Valid, TraceBudget.const]

theorem Valid.var {i : ℕ} (hi : 0 < i) : Valid i (var i) := by simp [Valid, TraceBudget.var, hi]

theorem Valid.scale (h : Valid d P) (c : ℝ) : Valid d (scale c P) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem Valid.add (hP : Valid d P) (hQ : Valid d Q) : Valid d (add P Q) :=
  fun t ht => (List.mem_append.mp ht).elim (hP t) (hQ t)

theorem Valid.mul (hP : Valid d P) (hQ : Valid e Q) : Valid (d+e) (mul P Q) := by
  intro t ht
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha₀, ha₁⟩ := hP a ha
  obtain ⟨hb₀, hb₁⟩ := hQ b hb
  refine ⟨fun i hi => (List.mem_append.mp hi).elim (ha₀ i) (hb₀ i), ?_⟩
  change (a.2 ++ b.2).sum ≤ d+e
  rw [List.sum_append]
  exact Nat.add_le_add ha₁ hb₁

theorem Valid.power (h : Valid d P) (n : ℕ) : Valid (n*d) (power P n) := by
  induction n with
  | zero => rw [TraceBudget.power, zero_mul]; exact Valid.const 1
  | succ n ih => rw [TraceBudget.power, Nat.succ_mul]; exact ih.mul h

theorem Valid.sum {ι : Type*} (s : Finset ι) (f : ι → Terms)
    (h : ∀ i ∈ s, Valid d (f i)) : Valid d (sum s f) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
  exact h i (Finset.mem_toList.mp hi) t ht

end Degree

def z (P : Terms) (i : Fin P.length) := (P.get i).1

def q (P : Terms) (i : Fin P.length) := (P.get i).2

theorem val_eq_sum (P : Terms) (x : ℕ → ℝ) :
    val P x = ∑ i, z P i * ((q P i).map x).prod :=
  (Fin.sum_univ_fun_getElem P (fun t => t.1 * (t.2.map x).prod)).symm

theorem mass_eq_sum (P : Terms) : mass P = ∑ i, |z P i| :=
  (Fin.sum_univ_fun_getElem P (fun t => |t.1|)).symm

theorem mass_nonneg (P : Terms) : 0 ≤ mass P := by
  rw [mass_eq_sum]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Valid.admissible {N : ℕ} {P : Terms} (h : Valid N P)
    (hm : mass P ≤ Real.exp ((N : ℝ)^2)) :
    RingSeries.admissible N univ (z P) (q P) := by
  refine ⟨fun i _ => ?_, (mass_eq_sum P).symm.le.trans hm⟩
  obtain ⟨hi, hd⟩ := h _ (List.get_mem P i)
  exact ⟨hi, (List.length_le_sum_of_one_le _ hi).trans hd, hd⟩

/-- One event works for every coefficient and every real drift. First
intersect the reality events at rational drifts, then use continuity of
the sample polynomial to extend to all real drifts. -/
theorem ae_X_real : ∀ᵐ ω ∂prob, ∀ (j : ℕ) (ξ : ℝ),
    ((TraceSystem.X j ξ ω).re : ℂ) = TraceSystem.X j ξ ω := by
  have hrat : ∀ᵐ ω ∂prob, ∀ (j : ℕ) (r : ℚ),
      star (TraceSystem.X j r ω) = TraceSystem.X j r ω :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => TraceSystem.X_real j r
  filter_upwards [TraceSystem.ae_all_X_eq_eval, hrat] with ω he hr
  intro j ξ
  have hc : Continuous (fun t : ℝ => TraceSystem.X j t ω) := by
    simp_rw [he j]
    exact (TraceSystem.XPoly j ω).continuous.comp Complex.continuous_ofReal
  apply Complex.conj_eq_iff_re.mp
  exact Rat.denseRange_cast.induction_on (p := fun t : ℝ =>
    star (TraceSystem.X j t ω) = TraceSystem.X j t ω) ξ (isClosed_eq hc.star hc) (hr j)

/-- Evaluation on the same event for all term lists, including constants
and the empty list. No degree or mass bound is needed for this identity. -/
theorem ae_all_poly_eq_val : ∀ᵐ ω ∂prob, ∀ (P : Terms) (ξ : ℝ),
    TraceSystem.poly univ (z P) (q P) ξ ω =
      val P (fun j => (TraceSystem.X j ξ ω).re) := by
  filter_upwards [ae_X_real] with ω h
  intro P ξ
  have hmon (w : List ℕ) : TraceSystem.mon w ξ ω =
      (((w.map fun j => (TraceSystem.X j ξ ω).re).prod : ℝ) : ℂ) := by
    induction w with
    | nil => simp [TraceSystem.mon]
    | cons j w ih =>
      change TraceSystem.X j ξ ω * TraceSystem.mon w ξ ω = _
      rw [ih, List.map_cons, List.prod_cons, Complex.ofReal_mul, h j ξ]
  rw [TraceSystem.poly, TraceSystem.polyC, Complex.re_sum, val_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul, hmon, Complex.ofReal_re]

theorem ae_poly_eq_val (P : Terms) : ∀ᵐ ω ∂prob, ∀ ξ : ℝ,
    TraceSystem.poly univ (z P) (q P) ξ ω =
      val P (fun j => (TraceSystem.X j ξ ω).re) :=
  ae_all_poly_eq_val.mono fun _ h => h P

end Hubbard.TraceBudget

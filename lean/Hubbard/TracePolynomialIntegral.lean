module

public import Hubbard.TraceNodes
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differentiation of random polynomials of bounded degree

The values at a fixed finite set of real nodes determine every drift
derivative. This gives integrability and permits differentiation of the
expectation without a separate uniform domination argument.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open Finset Polynomial MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {f : ℝ → Ω → ℂ}

def RandomPoly (μ : Measure Ω) (N : ℕ) (f : ℝ → Ω → ℂ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ t : ℝ, f t ω = p.eval (t:ℂ)

theorem RandomPoly.const (μ : Measure Ω) (g : Ω → ℂ) :
    RandomPoly μ 0 (fun _ => g) :=
  ae_of_all _ fun ω => ⟨C (g ω),by simp,by simp⟩

theorem RandomPoly.mul {M : ℕ} {g : ℝ → Ω → ℂ}
    (hf : RandomPoly μ N f) (hg : RandomPoly μ M g) :
    RandomPoly μ (N+M) (fun t ω => f t ω * g t ω) := by
  filter_upwards [hf,hg] with ω h₁ h₂
  obtain ⟨p,hp,he⟩ := h₁
  obtain ⟨q,hq,he'⟩ := h₂
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [he,he']⟩

theorem RandomPoly.const_mul (hf : RandomPoly μ N f) (c : Ω → ℂ) :
    RandomPoly μ N (fun t ω => c ω * f t ω) := by
  simpa only [zero_add] using (RandomPoly.const μ c).mul hf

theorem RandomPoly.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → Ω → ℂ)
    (h : ∀ i ∈ s, RandomPoly μ N (F i)) :
    RandomPoly μ N (fun t ω => ∑ i ∈ s, F i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ => ⟨0,by simp,by simp⟩
  | insert i s hi ih =>
    filter_upwards [h i (mem_insert_self ..),ih (fun j hj => h j (mem_insert_of_mem hj))]
      with ω h₁ h₂
    obtain ⟨p,hp,he⟩ := h₁
    obtain ⟨q,hq,he'⟩ := h₂
    refine ⟨p+q,(natDegree_add_le p q).trans (max_le hp hq),?_⟩
    intro t
    rw [sum_insert hi,he,he',eval_add]

def sample (i : Fin (N+1)) : ℂ := (i.val:ℂ)
def basis (N : ℕ) (i : Fin (N+1)) := Lagrange.basis univ sample i

theorem interpolate_real (p : Polynomial ℂ) (h : p.natDegree ≤ N) (t : ℝ) :
    p.eval (t:ℂ) = ∑ i, p.eval (sample i) * (basis N i).eval (t:ℂ) := by
  have hi : Function.Injective (@sample N) := by
    intro a b he
    apply Fin.ext
    unfold sample at he
    exact_mod_cast he
  have hd : p.degree < ↑(univ : Finset (Fin (N+1))).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le h
  have he := congrArg (Polynomial.eval (t:ℂ)) (Lagrange.eq_interpolate hi.injOn hd)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,basis] using he

theorem RandomPoly.eval (h : RandomPoly μ N f) :
    ∀ᵐ ω ∂μ, ∀ t, f t ω = ∑ i : Fin (N+1), f i.val ω * (basis N i).eval (t:ℂ) := by
  filter_upwards [h] with ω hω
  obtain ⟨p,hp,he⟩ := hω
  intro t
  simp only [he,Complex.ofReal_natCast]
  exact interpolate_real p hp t

theorem basis_deriv (N : ℕ) (i : Fin (N+1)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (basis N i).eval (x:ℂ))
      ((basis N i).derivative.eval (t:ℂ)) t :=
  ((basis N i).hasDerivAt (t:ℂ)).comp_ofReal

theorem RandomPoly.deriv (h : RandomPoly μ N f) (t : ℝ) :
    ∀ᵐ ω ∂μ, HasDerivAt (fun x => f x ω)
      (∑ i : Fin (N+1), f i.val ω * (basis N i).derivative.eval (t:ℂ)) t := by
  filter_upwards [h.eval] with ω hω
  simp_rw [show (fun x => f x ω) =
    fun x : ℝ => ∑ i : Fin (N+1), f i.val ω * (basis N i).eval (x:ℂ) from funext hω]
  exact HasDerivAt.fun_sum fun i _ => (basis_deriv N i t).const_mul _

theorem RandomPoly.integral_deriv (h : RandomPoly μ N f) (hi : ∀ t, Integrable (f t) μ)
    (t : ℝ) :
    Integrable (fun ω => _root_.deriv (fun x => f x ω) t) μ ∧
    HasDerivAt (fun x => ∫ ω, f x ω ∂μ) (∫ ω, _root_.deriv (fun x => f x ω) t ∂μ) t := by
  have hv (g : Fin (N+1) → ℂ) (i : Fin (N+1)) (_ : i ∈ univ) :
      Integrable (fun ω => f i.val ω * g i) μ := (hi i.val).mul_const _
  have he (g : Fin (N+1) → ℂ) :
      (∫ ω, ∑ i, f i.val ω * g i ∂μ) = ∑ i, (∫ ω, f i.val ω ∂μ) * g i := by
    rw [integral_finsetSum _ (hv g)]
    exact sum_congr rfl fun _ _ => integral_mul_const ..
  have ha (x : ℝ) : (∫ ω, f x ω ∂μ) =
      ∑ i : Fin (N+1), (∫ ω, f i.val ω ∂μ) * (basis N i).eval (x:ℂ) :=
    (integral_congr_ae (h.eval.mono fun _ hω => hω x)).trans (he _)
  let g := fun i => (basis N i).derivative.eval (t:ℂ)
  have hd : (fun ω => _root_.deriv (fun x => f x ω) t) =ᵐ[μ]
      (fun ω => ∑ i, f i.val ω * g i) := (h.deriv t).mono fun ω hω => hω.deriv
  refine ⟨(integrable_finsetSum _ (hv g)).congr hd.symm,?_⟩
  rw [integral_congr_ae hd,he]
  rw [funext ha]
  exact HasDerivAt.fun_sum fun i _ => (basis_deriv N i t).const_mul _

end Hubbard.TraceSystem

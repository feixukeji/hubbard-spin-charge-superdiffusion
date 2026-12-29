module

public import Hubbard.TraceSplitLawLimit

/-!
# Iterating the joint splitting law

At depth `k` the samples form an independent array indexed by `Fin (2^k)`.
The matrices are multiplied in array order, while the endpoint is the sum
of the corresponding scalar observables divided by `(√2)^k`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceBrownian

namespace Split

variable {α β S : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace S]
  {μ : Measure α} {ν : Measure β}

/-- Replace both independent copies of an observable by copies with the
same law, even if the underlying probability spaces are different. -/
theorem independent_copies [SFinite μ] [SFinite ν] {f : α → S} {g : β → S}
    (h : IdentDistrib f g μ ν) :
    IdentDistrib (Prod.map f f) (Prod.map g g) (μ.prod μ) (ν.prod ν) := by
  have hf := h.aemeasurable_fst
  have hg := h.aemeasurable_snd
  refine ⟨hf.prodMap hf, hg.prodMap hg, ?_⟩
  rw [← Measure.map_prod_map_of_aemeasurable _ _ hf hf,
    ← Measure.map_prod_map_of_aemeasurable _ _ hg hg, h.map_eq]

private theorem precomp_law {f : α → S} {g : β → α}
    (hf : AEMeasurable f μ) (hg : HasLaw g μ ν) : IdentDistrib f (f ∘ g) μ ν :=
  (hasLaw_map hf).identDistrib ((hasLaw_map hf).comp hg)

theorem halves_pi (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ) :
    HasLaw (halves N)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ))
      (Measure.pi fun _ : Fin (N+N) => μ) :=
  halves_hasLaw (Y := fun i (x : Fin (N+N) → α) => x i)
    (iIndepFun_pi (μ := fun _ : Fin (N+N) => μ) (X := fun _ => id)
      (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval (fun _ : Fin (N+N) => μ) i).hasLaw)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def batch {N : ℕ} (k : ℕ) (f : α → Matrix ι ι ℂ × ℝ) (x : Fin N → α) :=
  ((List.ofFn fun i => (f (x i)).1).prod, (∑ i, (f (x i)).2) / (Real.sqrt 2)^k)

omit [MeasurableSpace α] in
private theorem batch_succ (N k : ℕ) (f : α → Matrix ι ι ℂ × ℝ) :
    batch (N := N+N) (k+1) f =
      (join ∘ Prod.map (batch (N := N) k f) (batch (N := N) k f)) ∘ halves N := by
  funext x
  simp only [Function.comp_apply, Prod.map_apply, halves, batch, join, List.ofFn_add,
    List.prod_append, Fin.sum_univ_add, pow_succ, div_mul_eq_div_div, add_div]
  rfl

/-- Iterate any sequence of binary splitting identities. The starting
level `n` and the depth `k` can be chosen independently. -/
theorem dyadic_law [IsProbabilityMeasure μ]
    (f : ℕ → α → Matrix ι ι ℂ × ℝ)
    (h : ∀ n, IdentDistrib (f n) (join ∘ Prod.map (f (n+1)) (f (n+1))) μ (μ.prod μ))
    (n k : ℕ) :
    IdentDistrib (f n) (batch (N := 2^k) k (f (n+k))) μ (Measure.pi fun _ : Fin (2^k) => μ) := by
  induction k generalizing n with
  | zero =>
    have hp := precomp_law (h n).aemeasurable_fst
      (measurePreserving_eval (fun _ : Fin 1 => μ) 0).hasLaw
    simpa +unfoldPartialApp [batch, List.ofFn_succ, Function.comp_def] using hp
  | succ k ih =>
    have hi := ih (n+1)
    rw [show n+1+k = n+(k+1) by omega] at hi
    have hj := (h n).trans ((independent_copies hi).comp measurable_join)
    rw [show (2 : ℕ)^(k+1) = 2^k + 2^k by rw [pow_succ, mul_two], batch_succ]
    exact hj.trans (precomp_law hj.aemeasurable_snd (halves_pi μ _))

end Split

/-- Joint law of the spectral solution and the longitudinal endpoint
after `k` successive splits into independent halves. -/
theorem split_law_iter (z : ℂ) (ξ : ℝ) (k : ℕ) :
    IdentDistrib (fun ω => (G z ξ ω, m ω))
      (fun ω : Fin (2^k) → Ω =>
        ((List.ofFn fun i => G (z / (Real.sqrt 2 : ℂ)^k) ξ (ω i)).prod,
          (∑ i, m (ω i)) / (Real.sqrt 2)^k))
      prob (Measure.pi fun _ : Fin (2^k) => prob) := by
  let f := fun (n : ℕ) (ω : Ω) => (G (z / (Real.sqrt 2 : ℂ)^n) ξ ω, m ω)
  have hf (n : ℕ) :
      IdentDistrib (f n) (Split.join ∘ Prod.map (f (n+1)) (f (n+1))) prob (prob.prod prob) := by
    unfold f
    rw [pow_succ, div_mul_eq_div_div]
    exact split_law_drift _ ξ
  simpa +unfoldPartialApp only [f, Split.batch, Nat.zero_add, pow_zero, div_one] using
    Split.dyadic_law f hf 0 k

end Hubbard.TraceSystem

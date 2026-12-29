module

public import Hubbard.CubicBranchMass
public import Hubbard.CubicNodeStep
public import Hubbard.CubicStepAverage

/-!
# The actual children of an active word

A child is determined by a dyadic layer, an order and a branch.
Its label, axes, current and physical profile agree with the summands
in the averaged identity. The per-layer bound applies also to empty layers.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {C ρ R B : ℝ} {K : ℕ} {ε : ℝ}

theorem KernelMass.branch (h : KernelMass ρ C) (p : Model)
    (hr : ActiveScale K ε R ρ) (hk : 0 < K) (x : Node R ρ)
    {D : Option (Fin x.m) → ℝ}
    (hD : ∀ i, CoeffBound none (ρ*x.d/2) (partialAt i x.f) (D i))
    (n : ℕ) (σ : TripleOrder) (e : Branch x.m) :
    CoeffBound none (ρ * childScale K ε x.d n)
      (e.weight p σ • childProfile x.geo.slot σ e.current e.lead K ε x.d
        (R^(1/4:ℝ)) n (e.source x.f))
      (e.price p C K ε x.d x.M D n) := by
  have ht := childScale_half K hr.positive.le hr.small x.geo.pos.le n
  have hb := mul_le_mul_of_nonneg_left ht h.1.le
  have hs := (e.source_bound x.geo.pos h.1 x.coeff hD).shrink
    (mul_pos h.1 (childScale_pos K hr.positive x.geo.pos n)) (by linarith)
  have hx := h.child hk hr.positive x.geo.pos (by linarith [hr.threshold] : 1 ≤ R^(1/4:ℝ))
    x.geo.slot σ e.current e.lead n hs
  refine (hx.smul (e.weight p σ)).mono ?_
  refine (mul_le_mul_of_nonneg_right (e.weight_le p σ) hx.nonneg).trans_eq ?_
  unfold Branch.price Branch.reduced
  ring

def Node.evolve (x : Node R ρ) (h : KernelMass ρ C) (p : Model)
    (hr : ActiveScale K ε R ρ) (hk : 0 < K) (hact : R^(1/2:ℝ) < x.d)
    {D : Option (Fin x.m) → ℝ}
    (hD : ∀ i, CoeffBound none (ρ*x.d/2) (partialAt i x.f) (D i))
    (n : ℕ) (σ : TripleOrder) (e : Branch x.m) : Node R ρ :=
  x.next hr.log hact
    (((e.geometry x.geo).child hr.positive hr.small σ e.current e.lead K n).smul (e.weight p σ))
    (h.branch p hr hk x hD n σ e)
    (e.axes x.b x.a e.current) (childAxes (childEquiv x.geo.slot σ e.current) (e.axes x.b x.a))

theorem sum_layer {α : Type} [Fintype α] {N : ℕ} (f : ℕ → α → ℝ) (n : ℕ) :
    (∑ i : Fin N × α with i.1.val = n, f i.1.val i.2) =
      if n < N then ∑ a, f n a else 0 := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [← Finset.ite_sum_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = n then ∑ a, f k a else 0),
    Finset.sum_ite_eq']
  simp only [Finset.mem_range]

theorem ActiveScale.activeStep (h : KernelMass ρ C) (P : GainParameters (gainCost p C ρ))
    (hr : ActiveScale P.K P.ε R ρ) (hh : p.h = 0) (hu : p.U ≠ 0)
    (x : Node R ρ) (hact : R^(1/2:ℝ) < x.d)
    (hp : ∀ j < P.K, ‖relPrimitive hh gevreyCutoff R (width P.K P.ε x.d j)
      x.f x.b x.a none‖ ≤ B*x.d*x.M)
    (he : ∀ j < P.K, ‖stepError hh R (width P.K P.ε x.d j)
      (retainedScale (R^(1/4:ℝ)) (width P.K P.ε x.d j)) x.f x.b x.a‖ ≤
      B*R^(-1/8:ℝ)*x.M) :
    ActiveStep p P B x := by
  obtain ⟨D,hD,hs⟩ := x.coeff.derivatives
  obtain ⟨U,E,hU,hu',he'⟩ := hr.step_average hh hu P.K_pos x hact hp he
  let N := lastIndex (R^(1/4:ℝ)) (P.ε*x.d)+1
  let child := x.evolve h p hr P.K_pos hact hD
  refine ActiveStep.of_fintype (β := Fin N × TripleOrder × Branch x.m)
    (fun i => child i.1.val i.2.1 i.2.2) (fun i => i.1.val) U E ?_ hu' he' (fun _ => rfl) ?_
  · rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun n => ∑ a : TripleOrder × Branch x.m,
      (child n a.1 a.2).J p)]
    simp only [Fintype.sum_prod_type]
    exact hU
  · intro n
    rw [sum_layer (fun j (a : TripleOrder × Branch x.m) => (child j a.1 a.2).M) n]
    have hn := Branch.price_sum p h P.K P.eps_pos x.geo.pos x.coeff.nonneg
      (fun i => (hD i).nonneg) hs n
    split
    · rw [Fintype.sum_prod_type]
      exact hn
    · have hc := gainCost_pos p h
      have hd := decay_pos n
      have hε := P.eps_pos
      have hm := x.coeff.nonneg
      unfold multiplier
      positivity

end Hubbard.Line.Cubic

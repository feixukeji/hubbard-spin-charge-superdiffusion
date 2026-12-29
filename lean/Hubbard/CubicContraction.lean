module

public import Hubbard.CubicGain
public import Hubbard.ScaleRecursion

/-!
# From the layer estimate to the weighted cubic recursion

Each layer can have an arbitrary finite multiplicity, including zero.
The finite fibre sum is taken before the geometric series and before the
stopped-node recursion. The same constants work at every parent scale.
-/

@[expose] public section
noncomputable section
open Filter

namespace Hubbard.Line.Cubic

variable {C d M : ℝ} {ι : Type*}

def decay (n : ℕ) : ℝ := (2:ℝ) ^ (-(n:ℝ) * (1/2))

theorem decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

theorem decay_sq (n : ℕ) : decay n ^ 2 = ((2:ℝ)^n)⁻¹ := by
  rw [decay, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  rw [show -(n:ℝ)*(1/2)*2 = -(n:ℝ) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast]

theorem childScale_weight {K : ℕ} {ε : ℝ} (hε : 0 < ε) (hd : 0 < d) (κ : ℝ) (n : ℕ) :
    (d / childScale K ε d n)^κ * decay n =
      (fraction K ε)^(-κ) * weightedRatio κ ^ n := by
  have h := fraction_pos K hε
  have he : d / childScale K ε d n = (2:ℝ)^n / fraction K ε := by
    unfold childScale dyadic
    field_simp
  rw [he, Real.div_rpow (by positivity) h.le, div_eq_mul_inv, ← Real.rpow_neg h.le,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), weightedRatio_nat,decay]
  rw [mul_comm ((2:ℝ)^((n:ℝ)*κ)), mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

namespace GainParameters

variable (P : GainParameters C)

theorem geometric_bound (hC : 0 ≤ C) (hM : 0 ≤ M) (s : Finset ℕ) :
    (∑ n ∈ s, multiplier C P.K P.ε * (fraction P.K P.ε)^(-P.κ) *
      weightedRatio P.κ ^ n * M) ≤ M / 2 := by
  have hε := P.eps_pos
  have hfrac := fraction_pos P.K hε
  have hc : 0 ≤ multiplier C P.K P.ε := by unfold multiplier; positivity
  have hr := weightedRatio_pos P.κ
  have hg := (((hasSum_geometric_of_lt_one hr.le
    (weightedRatio_lt_one P.kappa_small.le)).mul_left
    (multiplier C P.K P.ε * (fraction P.K P.ε)^(-P.κ))).mul_right M)
  refine (hg.summable.sum_le_tsum s (fun _ _ => by positivity)).trans ?_
  rw [hg.tsum_eq]
  exact (mul_le_mul_of_nonneg_right P.weighted hM).trans_eq (by ring)

theorem contract (hC : 0 ≤ C) (hd : 0 < d) (hM : 0 ≤ M) (s : Finset ι)
    (index : ι → ℕ) (scale mass : ι → ℝ)
    (hs : ∀ i ∈ s, scale i = childScale P.K P.ε d (index i))
    (hg : ∀ n : ℕ, (∑ i ∈ s with index i = n, mass i) ≤
      multiplier C P.K P.ε * decay n * M) :
    (∑ i ∈ s, (d / scale i)^P.κ * mass i) ≤ M / 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem index)]
  refine le_trans (Finset.sum_le_sum ?_) (P.geometric_bound hC hM (s.image index))
  intro n _
  have hh := childScale_pos P.K P.eps_pos hd n
  have he : (∑ i ∈ s with index i = n, (d / scale i)^P.κ * mass i) =
      (d / childScale P.K P.ε d n)^P.κ * ∑ i ∈ s with index i = n, mass i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hs i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hg n) (by positivity :
    0 ≤ (d / childScale P.K P.ε d n)^P.κ)).trans_eq ?_
  rw [mul_assoc (multiplier ..) ((fraction _ _) ^ _), ← childScale_weight P.eps_pos hd]
  ring

theorem child_halves (hd : 0 ≤ d) (n : ℕ) :
    2 * childScale P.K P.ε d n ≤ d :=
  childScale_half P.K P.eps_pos.le P.eps_small hd n

theorem weighted_series :
    multiplier C P.K P.ε * (fraction P.K P.ε)^(-P.κ) *
      ∑' n : ℕ, (2:ℝ)^(-(n:ℝ)*(1/2-P.κ)) ≤ 1/2 := by
  rw [(weightedRatio_sum P.kappa_small.le).tsum_eq]
  exact P.weighted

theorem unweighted_series :
    multiplier C P.K P.ε * ∑' n : ℕ, decay n < 1/4 := by
  have hh := weightedRatio_sum (by norm_num : (0:ℝ) ≤ 1/4)
  simp only [sub_zero] at hh
  unfold decay
  rw [hh.tsum_eq]
  exact P.unweighted

/-- Assemble the recursion from a layerwise gain. All multiplicities
and layer indices are local to the active node. -/
def steps {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {j : ℝ → V} (F : CurrentFlow j) {R B : ℝ} (hC : 0 ≤ C)
    {Node : Type} (root : Node) (J : Node → V) (scale mass : Node → ℝ)
    (hJ : J root = j 0) (hR : scale root = R) (hroot : mass root = 1)
    (hs : ∀ x, 0 < scale x) (hr : ∀ x, scale x ≤ R) (hm : ∀ x, 0 ≤ mass x)
    (hstop : ∀ x, scale x ≤ R ^ (1/2 : ℝ) → ‖J x‖ ≤ B * mass x)
    (hstep : ∀ x, R ^ (1/2 : ℝ) < scale x →
      ∃ (m : ℕ) (child : Fin m → Node) (index : Fin m → ℕ) (U E : V),
        F.Generates U (J x + (∑ i, J (child i)) + E) ∧
        ‖U‖ ≤ B * scale x * mass x ∧ ‖E‖ ≤ B * R ^ (-1/8 : ℝ) * mass x ∧
        (∀ i, scale (child i) = childScale P.K P.ε (scale x) (index i)) ∧
        ∀ n, (∑ i : Fin m with index i = n, mass (child i)) ≤
          multiplier C P.K P.ε * decay n * mass x) :
    CubicSteps F R P.κ B where
  Node := Node
  root := root
  J := J
  d := scale
  M := mass
  root_J := hJ
  root_scale := hR
  root_mass := hroot
  scale_pos := hs
  scale_le := hr
  mass_nonneg := hm
  stop := hstop
  step x hx := by
    obtain ⟨m,child,index,U,E,hU,hu,he,hchild,hg⟩ := hstep x hx
    refine ⟨m,child,U,E,hU,hu,he,?_,?_⟩
    · exact fun i => by rw [hchild]; exact P.child_halves (hs x).le _
    · exact P.contract hC (hs x) (hm x) Finset.univ index
        (fun i => scale (child i)) (fun i => mass (child i)) (fun i _ => hchild i) hg

end GainParameters

end Hubbard.Line.Cubic

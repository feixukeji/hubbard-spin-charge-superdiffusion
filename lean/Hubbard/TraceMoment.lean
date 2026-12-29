module

public import Hubbard.TraceGenerator
public import Hubbard.TraceCounter

/-! # Tracing the Brownian tensor slots -/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open RingSeries TraceReplica TraceBrownian MeasureTheory Finset

variable (K : ℕ) (ξ : ℝ)

def scalar (ω : Ω) (a : Option ℕ) :=
  ∑ i ∈ axisStarts a, coeff K a.isNone ξ ω (requested a) i i

def traced (s : Slots) (ω : Ω) :=
  (s.map (scalar K ξ ω)).prod

theorem traced_sum (s : Slots) (ω : Ω) :
    traced K ξ s ω = ∑ x ∈ starts s, ∏ i,
      coeff K (s.get i).isNone ξ ω (requested (s.get i)) (x i) (x i) := by
  induction s with
  | nil => simp [traced,starts]
  | cons a s ih =>
    rw [show traced K ξ (a::s) ω = scalar K ξ ω a * traced K ξ s ω from rfl,
        ih,scalar,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← sum_product']
    refine sum_equiv (Fin.consEquiv (fun _ : Fin (s.length+1) => Fin 2)) ?_ ?_
    · exact fun z => mem_product.trans (starts_cons a s z.1 z.2).symm
    · intro z _
      erw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      rfl

theorem traced_tensor (s : Slots) (ω : Ω) :
    traced K ξ s ω =
      ∑ x ∈ starts s, ∏ i,
        solution (drives K s ξ i) (fields K s i) ω
          (initial K (s := s) x i) (finalIndex K s x i) := traced_sum _ _ _ _

theorem integrable_traced (s : Slots) : Integrable (traced K ξ s) prob := by
  change Integrable (fun ω => traced K ξ s ω) prob
  simp_rw [traced_tensor]
  exact integrable_finsetSum _ fun _ _ => integrable_prod_solution _ _ _ _

theorem integral_traced (s : Slots) :
    (∫ ω, traced K ξ s ω ∂prob) = targetMoment K s ξ := by
  simp_rw [traced_tensor]
  rw [integral_finsetSum _ (fun x _ => integrable_prod_solution (drives K s ξ) (fields K s)
    (initial K (s := s) x) (finalIndex K s x))]
  exact sum_congr rfl fun _ _ => integral_prod_solution _ _ _ _

theorem traced_slots (s : List ℕ) (u : ℕ) (ω : Ω) :
    traced K ξ (slots s u) ω =
      (coeff K true ξ ω 1 0 0)^u *
        (s.map fun k => ∑ i, coeff K false ξ ω k i i).prod := by
  simp [traced,slots,List.map_map,Function.comp_def,scalar,requested,axisStarts]

theorem traced_ae (s : List ℕ) (u : ℕ) (hK : 1 ≤ K) (hs : ∀ k ∈ s, k ≤ K) :
    traced K ξ (slots s u) =ᵐ[prob] moment s u ξ := by
  filter_upwards [coeff_scalar hK ξ] with ω hω
  rw [traced_slots,hω,moment]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  exact sum_congr rfl fun i _ => coeff_truncate (hs k hk) ξ ω i i

theorem integrable_moment (s : List ℕ) (u : ℕ) :
    Integrable (moment s u ξ) prob := by
  refine (integrable_traced (s.sum+1) ξ (slots s u)).congr (traced_ae _ _ _ _ (by omega) ?_)
  exact fun k hk => (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (by omega)

theorem integral_moment (s : List ℕ) (u : ℕ) (hd : 0 < u+s.sum) :
    (∫ ω, moment s u ξ ω ∂prob) = targetMoment (u+s.sum) (slots s u) ξ := by
  rw [← integral_traced]
  refine integral_congr_ae (traced_ae _ _ _ _ hd ?_).symm
  exact fun k hk => (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (Nat.le_add_left ..)

theorem moment_unmarked (p : Line.Model) (s : List ℕ) (u : ℕ) (hd : 0 < u+s.sum) :
    (∫ ω, moment s u 0 ω ∂prob) = limitWord p false s u :=
  (integral_moment _ _ _ hd).trans (value_and_deriv p s u hd).1

theorem moment_marked (p : Line.Model) (s : List ℕ) (u : ℕ) (hd : 0 < u+s.sum) :
    HasDerivAt (fun t => ∫ ω, moment s u (t * response p) ω ∂prob)
      (limitWord p true s u) 0 := by
  simp_rw [integral_moment _ s u hd]
  exact (value_and_deriv p s u hd).2

end Hubbard.TraceSystem

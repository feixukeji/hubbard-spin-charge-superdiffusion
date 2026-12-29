module

public import Hubbard.CubicAverageBound
public import Hubbard.CubicLeibniz
public import Hubbard.CubicContraction
public import Hubbard.CubicGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A single Gevrey radius for every averaged kernel and every child

The factor of three for derivative directions is accounted for before
the choice of radius. The choice is independent of the number of old
spins, the layer and the number of averaged widths.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {C d B D M ρ ε a₀ : ℝ} {K n g m : ℕ}

def kernelMajorant (C D B : ℝ) (w : List (Fin 3)) :=
  C^(w.length+1) * (w.length.factorial:ℝ)^2 * D⁻¹ ^ w.length * B

theorem charge_kernel (hC : 0 < C) (hd : 0 < D) (B : ℝ) :
    charge ((6*C)⁻¹ * D) (kernelMajorant C D B) =
      fun n => (1/2:ℝ)^n * (C*B) := by
  funext n
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold kernelMajorant
  rw [charge,factor,rowSum_length (fun k => C^(k+1) * (k.factorial:ℝ)^2 * D⁻¹ ^ k * B)]
  rw [Fintype.card_fin,Nat.cast_ofNat,pow_succ C]
  have he : ((6*C)⁻¹ * D)^n * 3^n * C^n * D⁻¹^n = (1/2:ℝ)^n := by
    rw [← mul_pow,← mul_pow,← mul_pow]
    congr 1
    field_simp
    norm_num
  rw [← he]
  field_simp

theorem mass_kernel (hC : 0 < C) (hd : 0 < D) (hb : 0 ≤ B) :
    MassBound ((6*C)⁻¹*D) (kernelMajorant C D B) (2*C*B) := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right (C*B)
  refine ⟨by positivity,fun _ => by unfold kernelMajorant; positivity,?_,?_⟩
  · rw [charge_kernel hC hd]
    exact hs.summable
  · rw [charge_kernel hC hd,hs.tsum_eq]
    exact le_of_eq (by ring)

def KernelMass (ρ C : ℝ) : Prop :=
  0 < ρ ∧ 0 < C ∧
  ∀ (lead : Bool) (σ : TripleOrder) (K : ℕ) (ε d a₀ : ℝ) (n : ℕ),
    0 < K → 0 < ε → 0 < d → 1 ≤ a₀ →
    CoeffBound 0 (ρ * childScale K ε d n) (avgKernel lead σ K ε d a₀ n)
      (C * decay n * (if lead then (Real.sqrt K)⁻¹ else ε*d))

theorem exists_kernelMass : ∃ ρ C : ℝ, KernelMass ρ C := by
  obtain ⟨C,hC,h⟩ := avgKernel_bound
  have hc : 0 < C := by linarith
  refine ⟨(6*C)⁻¹,2*C,by positivity,by positivity,?_⟩
  intro lead σ K ε d a₀ n hK hε hd ha
  have hD := childScale_pos K hε hd n
  have hδ : weightedRatio 0 ^ n = decay n := by rw [weightedRatio_nat,sub_zero]; rfl
  let b := if lead then (Real.sqrt K)⁻¹ else ε*d
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have hm := mass_kernel hc hD (mul_nonneg (decay_pos n).le hb)
  rw [← mul_assoc (2*C) (decay n) b] at hm
  refine ⟨avgKernel_smooth lead σ K hε hd a₀ n,avgKernel_translate lead σ K ε d a₀ n,
    _,hm,fun w => ⟨hm.nonneg w,fun s hs ξ => ?_⟩⟩
  have hh := h lead σ K ε d a₀ n hK hε hd ha w s hs ξ
  rw [hδ, mul_assoc _ (decay n)] at hh
  exact hh

theorem KernelMass.child (h : KernelMass ρ C) (hK : 0 < K) (hε : 0 < ε) (hd : 0 < d)
    (ha : 1 ≤ a₀) (hg : g ≤ m) (σ : TripleOrder) (q : InsertSites m) (lead : Bool) (n : ℕ)
    {f : Profile m} (hf : CoeffBound none (ρ * childScale K ε d n) f M) :
    CoeffBound none (ρ * childScale K ε d n) (childProfile hg σ q lead K ε d a₀ n f)
      (C * decay n * (if lead then (Real.sqrt K)⁻¹ else ε*d) * M) :=
  ((((h.2.2 lead σ K ε d a₀ n hK hε hd ha).insertTriple hf).rename
    (childEquiv hg σ q)).rebase none)

end Hubbard.Line.Cubic

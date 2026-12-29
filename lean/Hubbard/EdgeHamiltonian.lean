module

public import Hubbard.EdgeFock

/-!
# A common positive shift for all subsets of open bonds

The diagonal depends only on the total occupations. The Taylor expansion
of the exponential after shifting by the identity therefore assigns
nonnegative and reflection-invariant weights at every order.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge
open Classical Fock

variable {L : ℕ}

theorem num_eq (i : Fin L) (σ : Spin) :
    num c i σ = Matrix.diagonal (fun s => (occ s i σ : ℂ)) := by
  apply Matrix.ext
  intro s r
  rw [num,hop,c,mul_lower,raise_apply,Matrix.diagonal_apply]
  by_cases h : (i,σ) ∈ r
  · have hp : phase rank (i,σ) (r.erase (i,σ)) = phase rank (i,σ) r := by
      simpa only [phase,sign,lt_self_iff_false,ite_false,mul_one] using
        (Finset.prod_erase_mul (s := r) (fun z => sign rank (i,σ) z) h)
    have hs : phase rank (i,σ) r * phase rank (i,σ) r = 1 := by
      rw [phase, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun z _ => by unfold sign; split <;> simp
    by_cases he : s = r <;> simp [h, hp, he, hs, occ]
  · by_cases he : s = r <;> simp [h, he, occ]

theorem spin_eq (i : Fin L) :
    spinZ c i = Matrix.diagonal (fun s => (diff s i : ℂ) / 2) := by
  rw [spinZ, num_eq, num_eq, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext s
  simp [diff]; ring

theorem charge_eq (i : Fin L) :
    charge c i = Matrix.diagonal (fun s => ((mass s i : ℂ) - 1) / 2) := by
  rw [charge, num_eq, num_eq, Matrix.diagonal_add, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext s
  simp [mass]; ring

theorem interaction_eq (i : Fin L) :
    interaction c i = Matrix.diagonal (fun s =>
      ((mass s i : ℂ) - 1)^2 / 2 - 1/4) := by
  rw [interaction, num_eq, num_eq, ← Matrix.diagonal_one,
    ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases hu : (i,Spin.up) ∈ s <;> by_cases hd : (i,Spin.down) ∈ s <;>
    norm_num [mass, occ, hu, hd]

abbrev Bonds (L : ℕ) := Finset (Fin L × Fin L)
variable (U μ : ℝ) (B : Bonds L) (s r : Conf L)

def energy (s : Conf L) : ℝ :=
  U * (∑ i : Fin L, (((mass s i : ℝ) - 1)^2 / 2 - 1/4)) -
    2*μ * (∑ i : Fin L, ((mass s i : ℝ) - 1) / 2)

def offset (L : ℕ) := ∑ s : Conf L, |energy U μ s|

theorem energy_le : energy U μ s ≤ offset U μ L :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |energy U μ s|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ s))

def shifted (B : Bonds L) : Chain.Space L :=
  (offset U μ L : ℂ) • 1 - hamiltonian c Finset.univ B U μ 0

def jumpWeight (e : Fin L × Fin L) : ℝ :=
  (if Jump e.1 e.2 s r then 1 else 0) + (if Jump e.2 e.1 s r then 1 else 0)

def step : ℝ :=
  (if s = r then offset U μ L - energy U μ s else 0) + ∑ e ∈ B, jumpWeight s r e

theorem jumpWeight_nonneg (e : Fin L × Fin L) : 0 ≤ jumpWeight s r e := by
  unfold jumpWeight
  split_ifs <;> norm_num

theorem step_nonneg : 0 ≤ step U μ B s r := by
  apply add_nonneg _ (Finset.sum_nonneg fun e _ => jumpWeight_nonneg _ _ e)
  split
  · exact sub_nonneg.mpr (energy_le U μ s)
  · exact le_rfl

theorem step_mono {A : Bonds L} (ha : A ⊆ B) : step U μ A s r ≤ step U μ B s r :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ha fun e _ _ => jumpWeight_nonneg _ _ e)

theorem step_entry (hb : B ⊆ Chain.openBonds L) :
    shifted U μ B s r = (step U μ B s r : ℂ) := by
  have he : (∑ e ∈ B, bond c e.1 e.2) s r = (↑(∑ e ∈ B, jumpWeight s r e) : ℂ) := by
    rw [Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e h => ?_
    rw [bond_entry (.inl (Finset.mem_filter.mp (hb h)).2)]
    simp [jumpWeight]; split_ifs <;> simp
  simp only [shifted, hamiltonian, step, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, he, Complex.ofReal_zero, mul_zero, zero_smul,
    sub_zero, Matrix.sum_apply, interaction_eq, charge_eq,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : s = r
  · simp [h,energy]; ring
  · simp [h]

theorem step_small (h : step U μ B s r ≠ 0) (k : ℕ) :
    |height s k - height r k| ≤ 1 := by
  by_contra! hn
  have hne : s ≠ r := fun he => by simp [he] at hn
  have hj (x y : Fin L) : ¬ Jump x y s r :=
    fun he => hn.not_ge ((he.2 k).trans_le (pref_delta_le x y k))
  exact h (by simp [step, hne, jumpWeight,hj])

theorem step_turn {T : Type*} (R : T → T → Prop) (t₀ : T) (f : T → Conf L)
    {t u : T} (h : R t u) :
    step U μ B (turn R t₀ f t) (turn R t₀ f u) = step U μ B (f t) (f u) := by
  simp only [step, jumpWeight, energy, mass_turn, eq_turn R t₀ f h, jump_turn R t₀ f h]

end Hubbard.Edge


module

public import Hubbard.ChainTranslation
public import Hubbard.LineStateKMS

/-!
# Coherent Shiba transformations on centred Hubbard boxes

Use the parity of the *integer coordinate* i−n, not the index i of
a matrix in the chosen box. The finite unitary thus implements one
fixed substitution on every integer-site annihilator. Its Hamiltonian,
Gibbs and time-evolution identities hold on each box.
-/

@[expose] public section
noncomputable section

open Filter Topology Unitary
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

open Fock

/-- Particle–hole dual parameters. -/
def Model.shiba (p : Model) : Model := ⟨p.β, -p.U, p.h, p.μ⟩

@[simp] theorem Model.shiba_shiba (p : Model) : p.shiba.shiba = p := by
  simp [Model.shiba]

@[simp] theorem Model.shiba_beta (p : Model) : p.shiba.β = p.β := rfl

/-- Odd integer sites carry the minus sign, including negative odd sites. -/
def lineParity (x : ℤ) : Bool := decide (x % 2 = 1)

theorem lineParity_adjacent (x : ℤ) : lineParity x ≠ lineParity (x+1) := by
  simp [lineParity]
  omega

namespace Shiba

def colour (n : ℕ) (i : Fin (2*n+1)) : Bool := lineParity (pos i)

theorem colouring (n : ℕ) (e : Fin (2*n+1) × Fin (2*n+1))
    (he : e ∈ Chain.openBonds (2*n+1)) : colour n e.1 ≠ colour n e.2 := by
  have h := (Finset.mem_filter.mp he).2
  have hz : pos e.2 = pos e.1 + 1 := by unfold pos; omega
  rw [colour, colour, hz]
  exact lineParity_adjacent _

def implementer (n : ℕ) : unitary (Mat n) :=
  ((car_chain (2*n+1)).shiba_unitary (colour n)).choose

def onBox (n : ℕ) : Mat n ≃⋆ₐ[ℂ] Mat n :=
  conjStarAlgAut ℂ (Mat n) (implementer n)

theorem onBox_gen (n : ℕ) (i : Fin (2*n+1)) (s : Spin) :
    onBox n (annihilator i s) = Hubbard.shiba annihilator (colour n) i s :=
  ((car_chain (2*n+1)).shiba_unitary (colour n)).choose_spec i s

theorem onBox_H (p : Model) (n : ℕ) :
    onBox n (Chain.H (2*n+1) p.U p.μ p.h) =
      Chain.H (2*n+1) p.shiba.U p.shiba.μ p.shiba.h := by
  unfold Chain.H
  change _ = hamiltonian _ _ _ (-p.U) p.h p.μ
  rw [← hamiltonian_shiba annihilator (colour n) (car_chain _) _ _ (colouring n)]
  simp only [hamiltonian, bond, interaction, spinZ, charge, num, hop, map_sum, map_add,
    map_sub, map_smul, map_mul, map_neg, map_one, map_star, onBox_gen]

theorem onBox_expect (p : Model) (n : ℕ) (a : Mat n) :
    expect p.shiba n (box n) (onBox n a) = expect p n (box n) a := by
  rw [expect, expect, H_full, H_full, ← onBox_H, Model.shiba_beta]
  exact Thermal.gibbs_invariant (implementer n) _ _ _

theorem onBox_evolve (p : Model) (t : ℝ) (n : ℕ) (a : Mat n) :
    onBox n (Thermal.evolve t (Chain.H (2*n+1) p.U p.μ p.h) a) =
      Thermal.evolve t (Chain.H (2*n+1) p.shiba.U p.shiba.μ p.shiba.h) (onBox n a) := by
  rw [← onBox_H]
  exact (Thermal.evolve_equivariant (implementer n) _ _ _).symm

/-- Equality on a tail, allowing arbitrary values before a support fits. -/
def Related (X Y : Family) : Prop := ∀ᶠ n in atTop, onBox n (X n) = Y n

variable {X Y A B : Family}

theorem Related.add (h : Related X Y) (g : Related A B) : Related (X+A) (Y+B) := by
  filter_upwards [h, g] with n hn gn
  rw [Pi.add_apply, Pi.add_apply, map_add, hn, gn]

theorem Related.mul (h : Related X Y) (g : Related A B) : Related (X*A) (Y*B) := by
  filter_upwards [h, g] with n hn gn
  rw [Pi.mul_apply, Pi.mul_apply, map_mul, hn, gn]

theorem Related.adjoint (h : Related X Y) : Related (star X) (star Y) := by
  filter_upwards [h] with n hn
  rw [Pi.star_apply, Pi.star_apply, map_star, hn]

theorem Related.norm_eq (h : Related X Y) (hx : Quasi X) (hy : Quasi Y) :
    ‖ofQuasi hx‖ = ‖ofQuasi hy‖ := by
  refine tendsto_nhds_unique hx.tendsto_norm_ofQuasi (hy.tendsto_norm_ofQuasi.congr' ?_)
  filter_upwards [h] with n hn
  rw [← hn, StarAlgEquiv.norm_map]

theorem Related.act (h : Related X Y) (p : Model) (t : ℝ) :
    Related (act p (Complex.I * t) X) (act p.shiba (Complex.I * t) Y) := by
  filter_upwards [h] with n hn
  rw [act_evolve, act_evolve, onBox_evolve, hn]

theorem Related.state (h : Related X Y) (p : Model) (hx : Quasi X) (hy : Quasi Y) :
    state p (ofQuasi hx) = state p.shiba (ofQuasi hy) := by
  refine tendsto_nhds_unique (hx.tendsto_state p) ((hy.tendsto_state p.shiba).congr' ?_)
  filter_upwards [h] with n hn
  rw [finite, finite, ← hn, onBox_expect]

end Shiba
end Hubbard.Line


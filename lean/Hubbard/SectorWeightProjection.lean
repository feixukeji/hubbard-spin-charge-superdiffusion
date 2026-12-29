module

public import Hubbard.SectorWeightPick
public import Hubbard.EdgeHeight
public import Hubbard.SectorJensenInvariance

/-!
# Longitudinal sector projections on physical Hubbard chains

The two Boolean switches select which of the spin and charge totals are
constrained. A switched-off total is identically zero. Both eigenvalues
are in units of one half. In the occupation basis the product of the two
interpolation polynomials is exactly the diagonal indicator of the sector.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Sector
open Fock Line CARTrace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n L : ℕ} (s q : Bool)

def total (b : Bool) (j : Channel) (c : Fin n → Spin → Chain.Space L) : Chain.Space L :=
  if b then (2 : ℂ) • ∑ i, density c j i else 0

def projection (c : Fin n → Spin → Chain.Space L) (z : ℤ × ℤ) : Chain.Space L :=
  pick n z.1 (total s .spin c) * pick n z.2 (total q .charge c)

def zeroProjection (L : ℕ) := projection s q (annihilator (L := L)) 0

def siteValue (j : Channel) (t : Edge.Conf L) (i : Fin L) : ℤ :=
  match j with
  | .spin => Edge.diff t i
  | .charge => Edge.mass t i - 1

def value (b : Bool) (j : Channel) (e : Fin n → Fin L) (t : Edge.Conf L) : ℤ :=
  if b then ∑ i, siteValue j t (e i) else 0

def label (e : Fin n → Fin L) (t : Edge.Conf L) : ℤ × ℤ :=
  (value s .spin e t, value q .charge e t)

def labels (n : ℕ) := (levels n) ×ˢ (levels n)

theorem value_mem (b : Bool) (j : Channel) (e : Fin n → Fin L) (t : Edge.Conf L) :
    value b j e t ∈ levels n := by
  rw [levels_mem, value]
  split
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) ?_).trans (by simp)
    intro i _
    cases j with
    | spin => exact Edge.abs_diff_le t _
    | charge =>
      have hu := Edge.occ_le t (e i) .up
      have hd := Edge.occ_le t (e i) .down
      rw [siteValue, Edge.mass, abs_le]
      omega
  · simp

theorem label_mem (e : Fin n → Fin L) (t : Edge.Conf L) :
    label s q e t ∈ labels n :=
  Finset.mem_product.mpr ⟨value_mem _ _ _ _, value_mem _ _ _ _⟩

theorem num_diag (i : Fin L) (σ : Spin) :
    num annihilator i σ = Matrix.diagonal (fun t => (Edge.occ t i σ : ℂ)) := by
  apply Matrix.ext
  intro t r
  rw [num, hop, annihilator, mul_lower, raise_apply, Matrix.diagonal_apply]
  by_cases h : (i,σ) ∈ r
  · have hp : Fock.phase siteOrder (i,σ) (r.erase (i,σ)) = Fock.phase siteOrder (i,σ) r := by
      simpa only [Fock.phase, sign, lt_self_iff_false, ite_false, mul_one] using
        (Finset.prod_erase_mul (s := r) (fun z => sign siteOrder (i,σ) z) h)
    have hs : Fock.phase siteOrder (i,σ) r * Fock.phase siteOrder (i,σ) r = 1 := by
      rw [Fock.phase, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun z _ => by unfold sign; split <;> simp
    by_cases he : t = r <;> simp [h, hp, he, hs, Edge.occ]
  · by_cases he : t = r <;> simp [h, he, Edge.occ]

theorem density_diag (j : Channel) (i : Fin L) :
    (2 : ℂ) • density annihilator j i =
      Matrix.diagonal (fun t => (siteValue j t i : ℂ)) := by
  cases j with
  | spin =>
    rw [density, spinZ, smul_smul, show (2 : ℂ) * (1/2) = 1 by norm_num,
      one_smul, num_diag, num_diag, Matrix.diagonal_sub]
    congr 1
    funext t
    simp [siteValue, Edge.diff]
  | charge =>
    rw [density, charge, smul_smul, show (2 : ℂ) * (1/2) = 1 by norm_num,
      one_smul, num_diag, num_diag, Matrix.diagonal_add, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext t
    simp [siteValue, Edge.mass]

theorem sum_diag {α ι : Type*} [DecidableEq ι] (v : Finset α) (f : α → ι → ℂ) :
    (∑ i ∈ v, Matrix.diagonal (f i)) = Matrix.diagonal (fun t => ∑ i ∈ v, f i t) := by
  ext t r
  by_cases he : t = r <;> simp [Matrix.sum_apply, he]

theorem total_diag (b : Bool) (j : Channel) (e : Fin n → Fin L) :
    total b j (fun i => annihilator (e i)) =
      Matrix.diagonal (fun t => (value b j e t : ℂ)) := by
  have h (i : Fin n) :
      density (fun i => annihilator (e i)) j i = density annihilator j (e i) := by
    cases j <;> rfl
  cases b
  · simp [total, value]
  · simp only [total, value, ite_true, h, Finset.smul_sum, density_diag, sum_diag, Int.cast_sum]

theorem projection_diag (e : Fin n → Fin L) (z : ℤ × ℤ) :
    projection s q (fun i => annihilator (e i)) z =
      Matrix.diagonal (fun t => if label s q e t = z then (1 : ℂ) else 0) := by
  rw [projection, total_diag, total_diag, pick_diag _ _ _ (value_mem _ _ _),
    pick_diag _ _ _ (value_mem _ _ _), Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  simp only [label, Prod.ext_iff]
  split_ifs <;> simp_all

theorem projection_physical (z : ℤ × ℤ) :
    projection s q (annihilator (L := L)) z =
      Matrix.diagonal (fun t => if label s q id t = z then (1 : ℂ) else 0) :=
  projection_diag s q id z

theorem projection_self (z : ℤ × ℤ) :
    star (projection s q (annihilator (L := L)) z) = projection s q annihilator z := by
  rw [projection_physical, Matrix.star_eq_conjTranspose]
  ext t r
  by_cases h : t = r
  · subst r
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

theorem projection_sq (z : ℤ × ℤ) :
    projection s q (annihilator (L := L)) z * projection s q annihilator z =
      projection s q annihilator z := by
  rw [projection_physical, Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  split <;> simp

theorem total_comm (b : Bool) (j : Channel) (p : Model) (B : Finset (Fin L × Fin L)) :
    Commute (hamiltonian annihilator Finset.univ B p.U p.μ p.h)
      (total b j annihilator) := by
  rw [total]
  split
  · apply Commute.smul_right
    rw [commute_iff_lie_eq]
    exact (smul_eq_zero.mp ((car_chain L).total_conservation j B p.U p.μ p.h)).resolve_left
      Complex.I_ne_zero
  · exact Commute.zero_right _

theorem projection_comm (p : Model) (B : Finset (Fin L × Fin L)) (z : ℤ × ℤ) :
    Commute (hamiltonian annihilator Finset.univ B p.U p.μ p.h)
      (projection s q annihilator z) :=
  (pick_comm L _ (total_comm s .spin p B)).mul_right (pick_comm L _ (total_comm q .charge p B))

theorem total_shift [NeZero L] (a : Fin L) (b : Bool) (j : Channel) :
    ringShift a (total b j annihilator) = total b j annihilator := by
  rw [total]
  split
  · rw [map_smul, ringShift_total_density]
  · exact map_zero _

theorem zeroProjection_self (L : ℕ) : star (zeroProjection s q L) = zeroProjection s q L :=
  projection_self s q 0

theorem zeroProjection_sq (L : ℕ) :
    zeroProjection s q L * zeroProjection s q L = zeroProjection s q L :=
  projection_sq s q 0

theorem zeroProjection_comm (p : Model) (L : ℕ) :
    Commute (ringH p L) (zeroProjection s q L) :=
  projection_comm s q p _ _

theorem zeroProjection_shift [NeZero L] (a : Fin L) :
    ringShift a (zeroProjection s q L) = zeroProjection s q L := by
  rw [zeroProjection, projection, map_mul, pick_map, pick_map, total_shift, total_shift]

theorem projection_sum (n : ℕ) :
    (∑ z ∈ labels n, projection s q (annihilator (L := n)) z) = 1 := by
  simp_rw [projection_physical]
  rw [sum_diag, ← Matrix.diagonal_one]
  congr 1
  funext t
  simp [label_mem]

theorem total_match (b : Bool) (j : Channel) (c : Fin n → Spin → Chain.Space L) :
    Matches annihilator c Set.univ (total b j annihilator) (total b j c) := by
  rw [total, total]
  split
  · refine Matches.smul (Matches.sum fun i _ => ?_) _
    have h (σ : Spin) : Matches annihilator c Set.univ
        (num annihilator i σ) (num c i σ) :=
      (Matches.gen (Set.mem_univ i) σ).star.mul (Matches.gen (Set.mem_univ i) σ)
    cases j
    · exact ((h .up).sub (h .down)).smul _
    · exact (((h .up).add (h .down)).sub Matches.one).smul _
  · exact Matches.zero

theorem projection_match (c : Fin n → Spin → Chain.Space L) (z : ℤ × ℤ) :
    Matches annihilator c Set.univ (projection s q annihilator z) (projection s q c z) :=
  (pick_match _ _ (total_match s .spin c)).mul (pick_match _ _ (total_match q .charge c))

theorem pick_total_neg (b : Bool) (j : Channel) (z : ℤ) :
    pick n z (-(total b j (annihilator (L := n)))) =
      pick n (-z) (total b j annihilator) := by
  have ht : total b j (annihilator (L := n)) =
      Matrix.diagonal (fun t => (value b j id t : ℂ)) := total_diag b j id
  have he : -(total b j (annihilator (L := n))) =
      Matrix.diagonal (fun t => ((-value b j id t : ℤ) : ℂ)) := by
    rw [ht]
    ext t r
    by_cases h : t = r <;> simp [h]
  rw [he, ht, pick_diag n z (fun t => -value b j id t) (fun t =>
    levels_neg (value_mem b j id t)), pick_diag n (-z) _ (value_mem _ _ _)]
  congr 1
  funext t
  simp [neg_eq_iff_eq_neg]

theorem pick_total_comm (j k : Channel) (z v : ℤ) :
    Commute (pick n z (total s j (annihilator (L := n))))
      (pick n v (total q k annihilator)) := by
  have ht (b : Bool) (a : Channel) : total b a (annihilator (L := n)) =
      Matrix.diagonal (fun t => (value b a id t : ℂ)) := total_diag b a id
  rw [ht, ht, pick_diag _ _ _ (value_mem _ _ _), pick_diag _ _ _ (value_mem _ _ _),
    Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  exact mul_comm _ _

end Hubbard.Sector

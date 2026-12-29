module

public import Hubbard.BoxCore
public import Hubbard.Bilinear
import Mathlib.Tactic.Linarith

/-!
# Local decomposition and estimates in centred boxes

The bound is uniform in the box radius. Locality uses the even degree of
the Hamiltonian terms and applies also to odd observables.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {i j : ℤ} {S : Set ℤ}

theorem sum_sites (f : Fin (2*n+1) → Mat n) :
    ∑ i ∈ box n, f (site n i) = ∑ k, f k :=
  Finset.sum_bij (fun i _ => site n i) (fun _ _ => Finset.mem_univ _)
    (fun _ hi _ hj => site_inj hi hj)
    (fun x _ => ⟨pos x, pos_mem x, site_pos x⟩) (fun _ _ => rfl)

theorem sum_bonds (f : Fin (2*n+1) → Fin (2*n+1) → Mat n) :
    (∑ i ∈ box n, if i+1 ∈ box n then f (site n i) (site n (i+1)) else 0) =
    ∑ e ∈ Chain.openBonds (2*n+1), f e.1 e.2 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (site n i, site n (i+1))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hi
    have a := pos_site hi
    have b := pos_site hj
    unfold pos at a b
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro i hi j hj hij
    exact site_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      (congrArg Prod.fst hij)
  · intro e he
    have hh := (Finset.mem_filter.mp he).2
    have hp : pos e.1 + 1 = pos e.2 := by unfold pos; omega
    refine ⟨pos e.1, Finset.mem_filter.mpr ⟨pos_mem _, hp.symm ▸ pos_mem e.2⟩, ?_⟩
    simp [hp]

theorem sum_term (n : ℕ) (U μ h : ℝ) :
    ∑ i ∈ box n, term n U μ h i = Chain.H (2*n+1) U μ h := by
  rw [Chain.H, hamiltonian]
  unfold term onsite
  rw [Finset.sum_congr rfl (fun _ hi => ite_eq_left hi)]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_sites (interaction annihilator), sum_sites (charge annihilator),
    sum_sites (spinZ annihilator), sum_bonds (bond annihilator)]
  abel

theorem onsite_self (n : ℕ) (U μ h : ℝ) (i : ℤ) :
    star (onsite n U μ h i) = onsite n U μ h i := by
  simpa [hamiltonian, onsite] using
    (car_chain (2*n+1)).hamiltonian_selfAdjoint {site n i} ∅ U μ h

theorem term_self (n : ℕ) (U μ h : ℝ) (i : ℤ) :
    star (term n U μ h i) = term n U μ h i := by
  unfold term
  split_ifs <;> simp only [star_sub, onsite_self, star_zero, bond, hop, star_add, star_mul,
    star_star]; abel

theorem gen_mem {k : Fin (2*n+1)} (hk : pos k ∈ S) (s : Spin) :
    annihilator k s ∈ supp n S :=
  CARTrace.gen_mem (S := {i | pos i ∈ S}) hk s

theorem hop_mem (hx : i ∈ box n) (hi : i ∈ S)
    (hy : j ∈ box n) (hj : j ∈ S) (s : Spin) :
    hop annihilator (site n i) (site n j) s ∈ supp n S :=
  mul_mem (star_mem (gen_mem ((pos_site hx).symm ▸ hi) s)) (gen_mem ((pos_site hy).symm ▸ hj) s)

theorem dens_mem (q : Channel) (hx : i ∈ box n) (hi : i ∈ S) :
    dens n q i ∈ supp n S := by
  have hn := hop_mem hx hi hx hi
  cases q
  · exact (supp n S).smul_mem (sub_mem (hn .up) (hn .down)) _
  · exact (supp n S).smul_mem (sub_mem (add_mem (hn .up) (hn .down)) (one_mem _)) _

theorem onsite_mem (U μ h : ℝ) (hx : i ∈ box n) (hi : i ∈ S) :
    onsite n U μ h i ∈ supp n S := by
  have hp (s : Spin) := sub_mem (hop_mem hx hi hx hi s)
    ((supp n S).smul_mem (one_mem _) (1/2))
  exact sub_mem (sub_mem ((supp n S).smul_mem (mul_mem (hp .up) (hp .down)) _)
    ((supp n S).smul_mem (dens_mem .charge hx hi) _))
    ((supp n S).smul_mem (dens_mem .spin hx hi) _)

theorem term_mem (U μ h : ℝ) (hi : i ∈ S) (hj : i+1 ∈ S) :
    term n U μ h i ∈ supp n S := by
  rw [term]
  split
  · next hx =>
    apply sub_mem (onsite_mem U μ h hx hi)
    split
    · next hy =>
      have p := hop_mem hx hi hy hj
      have q := hop_mem hy hj hx hi
      exact add_mem (add_mem (p .up) (p .down)) (add_mem (q .up) (q .down))
    · exact zero_mem _
  · exact zero_mem _

private theorem term_gen_comm (U μ h : ℝ) (hi : i ∉ S) (hj : i+1 ∉ S)
    (k : Fin (2*n+1)) (hk : pos k ∈ S) (t : Spin) :
    Commute (term n U μ h i) (annihilator k t) := by
  have hp (x y : Fin (2*n+1)) (hx : pos x ∉ S) (s : Spin) :
      Commute (hop annihilator x y s) (annihilator k t) := by
    have hne : x ≠ k := fun he => hx (he.symm ▸ hk)
    rw [commute_iff_lie_eq, (car_chain _).hop_annihilate, ite_eq_right (fun he => hne he.1)]
  rw [term]
  split
  · next hx =>
    have hi' : pos (site n i) ∉ S := by rwa [pos_site hx]
    have hm := hp (site n i) (site n i) hi'
    have ho := Commute.one_left (annihilator k t)
    have hv (s : Spin) := (hm s).sub_left (ho.smul_left (1/2 : ℂ))
    have hq := (((hm .up).add_left (hm .down)).sub_left ho).smul_left (1/2 : ℂ)
    have hs := ((hm .up).sub_left (hm .down)).smul_left (1/2 : ℂ)
    have hu := ((hv .up).mul_left (hv .down)).smul_left (U : ℂ)
    refine (Commute.sub_left ((hu.sub_left (hq.smul_left (2*(μ:ℂ)))).sub_left
      (hs.smul_left (2*(h:ℂ)))) ?_)
    split
    · next hy =>
      have hj' : pos (site n (i+1)) ∉ S := by rwa [pos_site hy]
      have p := hp (site n i) (site n (i+1)) hi'
      have q := hp (site n (i+1)) (site n i) hj'
      exact ((p .up).add_left (p .down)).add_left ((q .up).add_left (q .down))
    · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Each Hamiltonian term commutes with the entire disjoint local algebra. -/
theorem term_comm (U μ h : ℝ) {X : Mat n} (hi : i ∉ S) (hj : i+1 ∉ S)
    (hx : X ∈ supp n S) : Commute (term n U μ h i) X := by
  unfold supp CARTrace.alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨k, hk, t, rfl⟩ := hx
    exact term_gen_comm U μ h hi hj k hk t
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add _ _ _ _ ha hb => exact ha.add_right hb
  | mul _ _ _ _ ha hb => exact ha.mul_right hb
  | star _ _ ha => simpa only [term_self] using ha.star_star

theorem term_pair_comm (n : ℕ) (U μ h : ℝ) (hij : 1 < |i-j|) :
    Commute (term n U μ h i) (term n U μ h j) := by
  rw [lt_abs] at hij
  refine term_comm U μ h (S := {j, j+1}) ?_ ?_ (term_mem U μ h (by simp) (by simp))
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- A CAR annihilator is a contraction. Use that its initial projection is
idempotent, avoiding any estimate depending on the Hilbert-space dimension. -/
theorem norm_annihilator {L : ℕ} (x : Fin L) (s : Spin) :
    ‖annihilator x s‖ ≤ 1 := by
  let a := annihilator x s
  have haa : a*a + a*a = 0 := (car_chain L).aa x s x s
  have ha : a*a = 0 := by
    have hh := congrArg (fun z => (1/2 : ℂ) • z) haa
    simpa only [smul_zero, ← two_smul ℂ, smul_smul, show (1/2 : ℂ)*2 = 1 by norm_num,
      one_smul] using hh
  have hd : a * star a = 1 - star a * a := eq_sub_of_add_eq ((car_chain L).diag x s)
  have he : star (star a * a) * (star a * a) = star a * a := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc a, hd, sub_mul, one_mul,
      mul_assoc (star a), ha, mul_zero, sub_zero]
  have h1 := congrArg norm he
  rw [CStarRing.norm_star_mul_self] at h1
  have h2 : ‖star a * a‖ ≤ 1 := by nlinarith [sq_nonneg (‖star a * a‖ - 1)]
  rw [CStarRing.norm_star_mul_self] at h2
  change ‖a‖ ≤ 1
  nlinarith [sq_nonneg (‖a‖ - 1)]

theorem norm_hop {L : ℕ} (x y : Fin L) (s : Spin) :
    ‖hop annihilator x y s‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact (mul_le_mul_of_nonneg_right (norm_annihilator x s) (norm_nonneg _)).trans
    (by rw [one_mul]; exact norm_annihilator y s)

private theorem norm_half : ‖(1/2:ℂ)‖ = 1/2 := by simp

theorem norm_density {L : ℕ} (q : Channel) (x : Fin L) :
    ‖density annihilator q x‖ ≤ 2 := by
  have hn (s : Spin) : ‖num annihilator x s‖ ≤ 1 := norm_hop x x s
  cases q
  · rw [density, spinZ, norm_smul, norm_half]
    linarith [norm_sub_le (num annihilator x .up) (num annihilator x .down), hn .up, hn .down]
  · rw [density, charge, norm_smul, norm_half]
    have ht := norm_sub_le (num annihilator x .up + num annihilator x .down) 1
    rw [norm_one] at ht
    linarith [norm_add_le (num annihilator x .up) (num annihilator x .down), hn .up, hn .down]

theorem norm_dens (n : ℕ) (q : Channel) (i : ℤ) :
    ‖dens n q i‖ ≤ 2 := norm_density q _

theorem norm_interaction {L : ℕ} (x : Fin L) :
    ‖interaction annihilator x‖ ≤ 4 := by
  have hn (s : Spin) : ‖num annihilator x s - (1/2 : ℂ) • (1 : Chain.Space L)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_half, norm_one, num]
    linarith [norm_hop x x s]
  exact (norm_mul_le _ _).trans ((mul_le_mul (hn .up) (hn .down)
    (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem norm_bond {L : ℕ} (x y : Fin L) : ‖bond annihilator x y‖ ≤ 4 := by
  have ht (a b : Fin L) : ‖hop annihilator a b .up + hop annihilator a b .down‖ ≤ 2 := by
    exact (norm_add_le _ _).trans ((add_le_add (norm_hop a b .up)
      (norm_hop a b .down)).trans (by norm_num))
  exact (norm_add_le _ _).trans ((add_le_add (ht x y) (ht y x)).trans (by norm_num))

theorem norm_onsite (n : ℕ) (U μ h : ℝ) (i : ℤ) :
    ‖onsite n U μ h i‖ ≤ 4 * (|U| + |μ| + |h|) := by
  have hq : ‖charge annihilator (site n i)‖ ≤ 2 := norm_density .charge _
  have hs : ‖spinZ annihilator (site n i)‖ ≤ 2 := norm_density .spin _
  unfold onsite
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left (norm_interaction (site n i)) (abs_nonneg U),
    mul_le_mul_of_nonneg_left hq (abs_nonneg μ), mul_le_mul_of_nonneg_left hs (abs_nonneg h)]

theorem norm_term (n : ℕ) (U μ h : ℝ) (i : ℤ) :
    ‖term n U μ h i‖ ≤ strength U μ h := by
  rw [term]
  split
  · refine (norm_sub_le _ _).trans ?_
    unfold strength
    split
    · linarith [norm_onsite n U μ h i, norm_bond (site n i) (site n (i+1))]
    · rw [norm_zero]
      linarith [norm_onsite n U μ h i]
  · rw [norm_zero]
    exact strength_nonneg U μ h

end Hubbard.Line

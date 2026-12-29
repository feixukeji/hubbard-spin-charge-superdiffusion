module

public import Hubbard.LineTranslation
public import Hubbard.LineLimit

/-!
# Translation invariance of the thermodynamic limit

We compare the same finite Hamiltonian before and after translating its
interaction indices. This comparison is exact. The two boundary corrections
then vanish by the mixing estimate in the actual Gibbs ensembles.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable {a x y : ℤ} {S : Finset ℤ} {n r N : ℕ} {X Y : Family}

def shiftSet (a : ℤ) (S : Finset ℤ) : Finset ℤ :=
  S.map ⟨fun i => i+a, fun _ _ => add_right_cancel⟩

theorem mem_shiftSet : x ∈ shiftSet a S ↔ x-a ∈ S := by
  rw [shiftSet, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i+a-a ∈ S
    simpa using hi
  · intro h
    exact ⟨x-a, h, sub_add_cancel _ _⟩

theorem shiftSet_window (a x : ℤ) (r : ℕ) :
    shiftSet a (window x r) = window (x+a) r := by
  ext i
  rw [mem_shiftSet, window, window, Finset.mem_Icc, Finset.mem_Icc]
  omega

theorem shiftMatch_hop (a : ℤ) (hx : x ∈ box n) (hy : y ∈ box n) (s : Spin) :
    ShiftMatch a n (hop annihilator (site n x) (site n y) s)
      (hop annihilator (site (n+a.natAbs) (x+a)) (site (n+a.natAbs) (y+a)) s) :=
  (shiftMatch_gen a hx s).star.mul (shiftMatch_gen a hy s)

theorem shiftMatch_dens (a : ℤ) (hx : x ∈ box n) (q : Channel) :
    ShiftMatch a n (dens n q x) (dens (n+a.natAbs) q (x+a)) := by
  have p := shiftMatch_hop a hx hx
  cases q
  · exact ((p .up).sub (p .down)).smul (1/2)
  · exact (((p .up).add (p .down)).sub Matches.one).smul (1/2)

variable (p : Model)

theorem shiftMatch_onsite (a : ℤ) (hx : x ∈ box n) :
    ShiftMatch a n (onsite n p.U p.μ p.h x)
      (onsite (n+a.natAbs) p.U p.μ p.h (x+a)) := by
  have u (s : Spin) := (shiftMatch_hop a hx hx s).sub (Matches.one.smul (1/2))
  exact ((((u .up).mul (u .down)).smul _).sub
    ((shiftMatch_dens a hx .charge).smul _)).sub ((shiftMatch_dens a hx .spin).smul _)

theorem shiftMatch_term (a : ℤ) (hx : x ∈ box n) (hy : x+1 ∈ box n) :
    ShiftMatch a n (term n p.U p.μ p.h x)
      (term (n+a.natAbs) p.U p.μ p.h (x+a)) := by
  rw [term, term, ite_eq_left hx, ite_eq_left hy, ite_eq_left (box_add a hx),
    show x+a+1 = x+1+a by omega, ite_eq_left (box_add a hy)]
  have u := shiftMatch_hop a hx hy
  have v := shiftMatch_hop a hy hx
  exact (shiftMatch_onsite p a hx).sub (((u .up).add (u .down)).add ((v .up).add (v .down)))

theorem shiftMatch_H (a : ℤ) (hS : ∀ i ∈ S, i ∈ box n ∧ i+1 ∈ box n) :
    ShiftMatch a n (H p n S) (H p (n+a.natAbs) (shiftSet a S)) := by
  rw [H, H, shiftSet, Finset.sum_map]
  exact Matches.sum fun i hi => shiftMatch_term p a (hS i hi).1 (hS i hi).2

theorem shiftMatch_expect {U : Mat n} {V : Mat (n+a.natAbs)}
    (h : ShiftMatch a n U V) (hS : ∀ i ∈ S, i ∈ box n ∧ i+1 ∈ box n) :
    expect p n S U = expect p (n+a.natAbs) (shiftSet a S) V :=
  (shiftMatch_H p a hS).gibbs_eq h (car_chain _) ((car_chain _).reindex (shiftEmb n a)) _

theorem shiftMatch_corr {U U' : Mat n} {V V' : Mat (n+a.natAbs)}
    (h : ShiftMatch a n U V) (h' : ShiftMatch a n U' V') (t : ℝ)
    (hS : ∀ i ∈ S, i ∈ box n ∧ i+1 ∈ box n) :
    Thermal.corr p.β t (H p n S) U U' =
      Thermal.corr p.β t (H p (n+a.natAbs) (shiftSet a S)) V V' :=
  (shiftMatch_H p a hS).corr_eq h h' (car_chain _) ((car_chain _).reindex (shiftEmb n a)) _ _

theorem Translates.hamiltonian (a : ℤ) (S : Finset ℤ) :
    Translates a (fun n => H p n S) (fun n => H p n (shiftSet a S)) := by
  have he (i : ℤ) : ∀ᶠ n in atTop, i ∈ box n ∧ i+1 ∈ box n := by
    filter_upwards [eventually_ge_atTop i.natAbs, eventually_ge_atTop (i+1).natAbs] with n h₁ h₂
    exact ⟨box_mono h₁ (mem_box_natAbs _), box_mono h₂ (mem_box_natAbs _)⟩
  exact ((eventually_all_finset S).mpr fun i _ => he i).mono fun _ h => shiftMatch_H p a h

theorem Translates.conj_window (h : Translates a X Y) (z : ℂ) (x : ℤ) (r : ℕ) :
    Translates a (fun n => conj p z n (window x r) (X n))
      (fun n => conj p z n (window (x+a) r) (Y n)) := by
  have hh := Translates.hamiltonian p a (window x r)
  rw [shiftSet_window] at hh
  have k := hh.smul z
  exact (k.exp.mul h).mul k.neg.exp

theorem LocalAt.compare_translated (a : ℤ) (hx : LocalAt r X) (hn : r + N + a.natAbs ≤ n) :
    ‖finite p X (n+a.natAbs) -
      expect p (n+a.natAbs) (shiftSet a (interior n)) (X (n+a.natAbs))‖ ≤
      4 * ‖X r‖ * rate p ^ N := by
  have hm : r ≤ n+a.natAbs := by omega
  rw [hx.norm_eq le_rfl hm]
  refine compare_inside p (l := -(r:ℤ)) (r := r) (by omega)
    (supp_mono ?_ (hx.mem _ hm)) ?_
  · intro i hi
    exact mem_box.mp hi
  · intro i hi hi'
    rw [mem_box, mem_shiftSet, interior, Finset.mem_Ico]
    omega

theorem Translates.omega_eq (h : Translates a X Y) (hx : Local X) (hy : Local Y) :
    omega p X = omega p Y := by
  have ht := (hx.tendsto p).sub ((hy.tendsto p).comp (tendsto_add_atTop_nat a.natAbs))
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  have hb (N : ℕ) : ‖omega p X - omega p Y‖ ≤ (4 * ‖X r‖ + 4 * ‖Y s‖) * rate p ^ N := by
    refine le_of_tendsto ht.norm ?_
    filter_upwards [h, eventually_ge_atTop (r+N), eventually_ge_atTop (s+N+a.natAbs)]
      with n hn h₁ h₂
    have hf := hr.compare_interior p h₁ (le_refl n)
    have hg := hs.compare_translated p a h₂
    have he : expect p n (interior n) (X n) =
        expect p (n+a.natAbs) (shiftSet a (interior n)) (Y (n+a.natAbs)) := by
      refine shiftMatch_expect p hn ?_
      intro i hi
      rw [interior, Finset.mem_Ico] at hi
      rw [mem_box, mem_box]
      omega
    rw [he] at hf
    rw [norm_sub_rev] at hg
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hf hg)
  have ht' := (rate_tendsto p).const_mul (4 * ‖X r‖ + 4 * ‖Y s‖)
  rw [mul_zero] at ht'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto ht' (Eventually.of_forall hb)))

theorem omega_dens_add (q : Channel) (x a : ℤ) :
    omega p (fun n => dens n q (x+a)) = omega p (fun n => dens n q x) :=
  ((Translates.dens a x q).omega_eq p (local_dens x q) (local_dens _ q)).symm

end Hubbard.Line

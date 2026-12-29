module

public import Hubbard.LineSeam

/-!
# Folding a physical ring into a nearest-neighbour chain

Each shell collects a right bond and its matching left bond. One deletion
therefore isolates the central interval even in the presence of the periodic
fermion hopping term. No transformation of the fermionic representation is
used. The central and outer parts are supported on disjoint site sets.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) {n : ℕ} {B : Mat n} {i j : ℤ}

def folded (B : Mat n) (j : ℤ) : Mat n :=
  if 0 ≤ j then
    term n p.U p.μ p.h j + term n p.U p.μ p.h (-j-1) +
      (if j = (n:ℤ)-1 then B else 0)
  else 0

theorem folded_eq_zeroSeam (B : Mat n) (hj : j < (n:ℤ)-1) :
    folded p B j = folded p (0 : Mat n) j := by
  simp only [folded, ite_eq_right hj.ne]

theorem folded_self (hb : IsSeam p B) (j : ℤ) : star (folded p B j) = folded p B j := by
  unfold folded
  split_ifs <;> simp only [star_add, star_zero, term_self, hb.self]

theorem folded_norm (hb : IsSeam p B) (j : ℤ) :
    ‖folded p B j‖ ≤ 5 * strength p.U p.μ p.h := by
  have h := strength_nonneg p.U p.μ p.h
  rw [folded]
  split
  · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (norm_term ..) (norm_term ..)) le_rfl).trans ?_
    split
    · linarith [hb.le]
    · rw [norm_zero]
      linarith
  · rw [norm_zero]
    positivity

theorem folded_supported (hb : IsSeam p B) (j : ℤ) : ShellSupported j (folded p B j) := by
  rw [folded]
  split
  · refine ((term_supported p n ?_ ?_).add (term_supported p n ?_ ?_)).add ?_
    · simp only [shell, Set.mem_ofPred_eq]; omega
    · simp only [shell, Set.mem_ofPred_eq]; omega
    · simp only [shell, Set.mem_ofPred_eq]; omega
    · simp only [shell, Set.mem_ofPred_eq]; omega
    split
    · next he => rw [he]; exact hb.supported
    · exact ShellSupported.zero ..
  · exact ShellSupported.zero ..

theorem folded_comm (hb : IsSeam p B) (h : 1 < |i-j|) :
    Commute (folded p B i) (folded p B j) := by
  refine (folded_supported p hb i).comm ?_ (folded_supported p hb j).mem
  rw [lt_abs] at h
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  simp only [shell, Set.mem_ofPred_eq] at hi hj
  omega

theorem folded_sum (hn : 0 < n) (B : Mat n) :
    (∑ j ∈ Finset.Icc (0:ℤ) n, folded p B j) = H p n (box n) + B := by
  let f := term n p.U p.μ p.h
  have hneg : (∑ j ∈ Finset.Icc (0:ℤ) n, f (-j-1)) =
      ∑ i ∈ Finset.Icc (-(n:ℤ)-1) (-1), f i := by
    refine Finset.sum_bij (fun j _ => -j-1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i _ j _ h
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨-i-1, Finset.mem_Icc.mpr (by omega), by omega⟩
  have hd : Disjoint (Finset.Icc (0:ℤ) n) (Finset.Icc (-(n:ℤ)-1) (-1)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    rw [Finset.mem_Icc] at hi hj
    omega
  have hu : Finset.Icc (0:ℤ) n ∪ Finset.Icc (-(n:ℤ)-1) (-1) =
      insert (-(n:ℤ)-1) (box n) := by
    ext i
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_insert, mem_box]
    omega
  have he : -(n:ℤ)-1 ∉ box n := by rw [mem_box]; omega
  have hf : f (-(n:ℤ)-1) = 0 := by unfold f; rw [term, ite_eq_right he]
  have hm : (n:ℤ)-1 ∈ Finset.Icc (0:ℤ) n := Finset.mem_Icc.mpr (by omega)
  unfold f at hf
  unfold folded
  rw [Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_Icc.mp hj).1),
    Finset.sum_add_distrib, Finset.sum_add_distrib, hneg, ← Finset.sum_union hd,
    hu, Finset.sum_insert he, hf, zero_add, Finset.sum_ite_eq', ite_eq_left hm]
  rfl

end Hubbard.Line
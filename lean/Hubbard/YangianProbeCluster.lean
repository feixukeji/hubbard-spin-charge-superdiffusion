module

public import Hubbard.YangianProbeBulk

/-!
# Uniform finite-volume three-point estimate

Among the gaps of one bond and two ordered spin sites, at least one
separates an observable with zero mean. If the first spin is isolated
on the left, it may be moved past the disjoint current by the CAR.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock Yangian Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) {L N : ℕ} {x y z : ℤ} {X Y : Mat L}

private lemma finite_cluster_product
    (hc : expect p L (openSites L) X = 0 ∨ expect p L (openSites L) Y = 0)
    (hn : ‖X‖ * ‖Y‖ ≤ 4)
    (hg : (X ∈ supp L (Set.Iic x) ∧ Y ∈ supp L (Set.Ioi (x+N-1))) ∨
      (X ∈ supp L (Set.Ioi (x+N-1)) ∧ Y ∈ supp L (Set.Iic x))) :
    ‖expect p L (openSites L) (X*Y)‖ ≤ 8 * rate p ^ N := by
  have hh : ‖cov p L (openSites L) X Y‖ ≤ rate p ^ N * (2 * ‖X‖ * ‖Y‖) := by
    rcases hg with h|h
    · exact cluster p _ h.1 h.2
    · exact cluster_rev p _ h.1 h.2
  have he : cov p L (openSites L) X Y = expect p L (openSites L) (X*Y) := by
    rcases hc with h|h <;> simp [cov,h]
  rw [he] at hh
  rw [mul_comm (8:ℝ)]
  have hp := rate_pos p
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma current_mem (h : probeFits L 0 x) {T : Set ℤ} (ha : x ∈ T)
    (hb : x+1 ∈ T) : currentAt .spin x L ∈ supp L T := by
  rw [probeFits,width_zero] at h
  exact currentAt_mem _ _ (openSites_mem_box h.1) (openSites_mem_box h.2) ha hb

private lemma spin_mem (h : x ∈ openSites L) {T : Set ℤ} (ha : x ∈ T) (s : Spin) :
    SAt x s L ∈ supp L T := SAt_mem (openSites_mem_box h) ha s

lemma currentAt_spin_commute (h : probeFits L 0 x) (hy : y ∈ openSites L)
    (hxy : y < x) (s : Spin) : Commute (currentAt .spin x L) (SAt y s L) := by
  rw [probeFits,width_zero] at h
  have ha : site L x ≠ site L y := fun e => hxy.ne'
    (site_inj (openSites_mem_box h.1) (openSites_mem_box hy) e)
  have hb : site L (x+1) ≠ site L y := fun e => (show x+1 ≠ y by omega)
    (site_inj (openSites_mem_box h.2) (openSites_mem_box hy) e)
  have he (a b : Fin (2*L+1)) (t : Spin) : hop annihilator a b t = E annihilator a t b t := rfl
  rw [commute_iff_lie_eq]
  simp only [currentAt,current,spinCurrent,flux,sub_lie,smul_lie,SAt,S,he,
    E_lie (car_chain _),ha,hb,false_and,ite_false,sub_self,smul_zero]

lemma open_JJ_cluster (h : probeFits L 0 x) (h' : probeFits L 0 (x+z))
    (hN : 1 ≤ N) (hg : 8*N ≤ z.natAbs) :
    ‖expect p L (openSites L) (currentAt .spin x L * currentAt .spin (x+z) L)‖ ≤
      8 * rate p ^ N := by
  have hn : ‖currentAt .spin x L‖ * ‖currentAt .spin (x+z) L‖ ≤ 4 :=
    (mul_le_mul (norm_currentAt ..) (norm_currentAt ..) (norm_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  rcases le_total 0 z with hz|hz
  · refine finite_cluster_product p (x := x+1) (Or.inl (open_current_zero p h)) hn
      (Or.inl ⟨current_mem h ?_ ?_,current_mem h' ?_ ?_⟩)
    all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega
  · refine finite_cluster_product p (x := x+z+1) (Or.inl (open_current_zero p h)) hn
      (Or.inr ⟨current_mem h ?_ ?_,current_mem h' ?_ ?_⟩)
    all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega

lemma open_JSS_cluster (hx : probeFits L 0 x) (hy : y ∈ openSites L) (hz : z ∈ openSites L)
    (hyz : y < z) (s t : Spin) (hN : 1 ≤ N)
    (hg : 8*(N:ℤ) ≤ z-y + |y-x|) :
    ‖expect p L (openSites L) (currentAt .spin x L * (SAt y s L * SAt z t L))‖ ≤
      8 * rate p ^ N := by
  have nj := norm_currentAt .spin x L
  have ns := norm_SAt L y s
  have nt := norm_SAt L z t
  have h₁ : ‖currentAt .spin x L‖ * ‖SAt y s L * SAt z t L‖ ≤ 4 :=
    (mul_le_mul nj (norm_mul_le_of_le ns nt) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  rcases le_or_gt (x+1+N) y with he|he
  · refine finite_cluster_product p (x := x+1) (Or.inl (open_current_zero p hx)) h₁
      (Or.inl ⟨current_mem hx ?_ ?_,mul_mem (spin_mem hy ?_ _) (spin_mem hz ?_ _)⟩)
    all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega
  rcases le_or_gt (z+N) x with he'|he'
  · refine finite_cluster_product p (x := z) (Or.inl (open_current_zero p hx)) h₁
      (Or.inr ⟨current_mem hx ?_ ?_,mul_mem (spin_mem hy ?_ _) (spin_mem hz ?_ _)⟩)
    all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega
  rcases le_or_gt (max (x+1) y + N) z with hr|hr
  · rw [← mul_assoc]
    have h₂ : ‖currentAt .spin x L * SAt y s L‖ * ‖SAt z t L‖ ≤ 4 :=
      (mul_le_mul (norm_mul_le_of_le nj ns) nt (norm_nonneg _) (by norm_num)).trans
        (by norm_num)
    refine finite_cluster_product p (x := max (x+1) y) (Or.inr (open_S_zero p hz t)) h₂
      (Or.inl ⟨mul_mem (current_mem hx ?_ ?_) (spin_mem hy ?_ _),spin_mem hz ?_ _⟩)
    all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega
  have hl : y + N ≤ x ∧ y + N ≤ z := by
    rw [abs_eq_max_neg] at hg
    omega
  rw [← mul_assoc, (currentAt_spin_commute hx hy (by omega) s).eq, mul_assoc]
  have h₃ : ‖SAt y s L‖ * ‖currentAt .spin x L * SAt z t L‖ ≤ 4 :=
    (mul_le_mul ns (norm_mul_le_of_le nj nt) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  refine finite_cluster_product p (x := y) (Or.inl (open_S_zero p hy s)) h₃
    (Or.inl ⟨spin_mem hy ?_ _,mul_mem (current_mem hx ?_ ?_) (spin_mem hz ?_ _)⟩)
  all_goals simp only [Set.mem_Ioi,Set.mem_Iic]; omega

end Hubbard.Line

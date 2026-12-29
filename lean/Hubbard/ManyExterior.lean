module

public import Hubbard.LineManyBlock

/-!
# A two-sided cluster estimate around a marked interval

An exterior observable is built from sums of products of left and right
observables, with an explicit bound on their projective norm. Three
single-cut applications of Gibbs clustering give decay against a middle
observable. Both exterior factors may be present.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

structure Gap where
  l : ℤ
  r : ℤ
  n : ℕ
  hn : 0 < n
  sep : l + n ≤ r

namespace Gap
def left (g : Gap) := Set.Iic g.l
def right (g : Gap) := Set.Ioi (g.r+g.n-1)
def mid (g : Gap) := Set.Icc (g.l+g.n) g.r

theorem lr (g : Gap) : Disjoint g.left g.right := by
  rw [Set.disjoint_left]
  simp only [left,right,Set.mem_Iic,Set.mem_Ioi]
  have := g.sep
  have := g.hn
  omega

theorem lm (g : Gap) : Disjoint g.left g.mid := by
  rw [Set.disjoint_left]
  simp only [left,mid,Set.mem_Iic,Set.mem_Icc]
  have := g.hn
  omega

theorem rm (g : Gap) : Disjoint g.right g.mid := by
  rw [Set.disjoint_left]
  simp only [right,mid,Set.mem_Ioi,Set.mem_Icc]
  have := g.hn
  omega

end Gap

inductive Exterior (g : Gap) : ChainAlg → ℝ → Prop where
  | tensor {L R : ChainAlg} (hl : L ∈ evenAlg annihilate g.left)
      (hr : R ∈ evenAlg annihilate g.right) : Exterior g (L*R) (‖L‖ * ‖R‖)
  | add {A B : ChainAlg} {C D : ℝ} (h : Exterior g A C) (k : Exterior g B D) :
      Exterior g (A+B) (C+D)
  | smul {A : ChainAlg} {C : ℝ} (z : ℂ) (h : Exterior g A C) : Exterior g (z • A) (‖z‖ * C)
  | mono {A : ChainAlg} {C D : ℝ} (h : Exterior g A C) (hcd : C ≤ D) : Exterior g A D

namespace Exterior

variable {g : Gap} {A B L R : ChainAlg} {C D : ℝ}

theorem left (h : A ∈ evenAlg annihilate g.left) : Exterior g A ‖A‖ := by
  simpa only [mul_one,norm_one_line] using tensor h (one_mem _)

theorem right (h : A ∈ evenAlg annihilate g.right) : Exterior g A ‖A‖ := by
  simpa only [one_mul,norm_one_line] using tensor (one_mem _) h

theorem one (g : Gap) : Exterior g 1 1 := by
  simpa only [norm_one_line] using left (g := g) (one_mem _)

theorem norm (h : Exterior g A C) : ‖A‖ ≤ C := by
  induction h with
  | tensor => exact norm_mul_le _ _
  | add _ _ i j => exact norm_add_le_of_le i j
  | smul z _ i => rw [norm_smul]; exact mul_le_mul_of_nonneg_left i (norm_nonneg _)
  | mono _ h i => exact i.trans h

theorem nonneg (h : Exterior g A C) : 0 ≤ C := (norm_nonneg _).trans h.norm

theorem sub (h : Exterior g A C) (k : Exterior g B D) : Exterior g (A-B) (C+D) := by
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg]
    using h.add (k.smul (-1))

theorem adjoint (h : Exterior g A C) : Exterior g (star A) C := by
  induction h with
  | tensor hl hr =>
    rw [star_mul, (even_comm car_line g.lr.symm (star_mem hr) (evenAlg_le (star_mem hl))).eq]
    simpa only [norm_star] using tensor (star_mem hl) (star_mem hr)
  | add _ _ i j => rw [star_add]; exact i.add j
  | smul z _ i => rw [star_smul]; simpa only [norm_star] using i.smul (star z)
  | mono _ h i => exact i.mono h

private theorem tensor_mul (hl : L ∈ evenAlg annihilate g.left)
    (hr : R ∈ evenAlg annihilate g.right) (h : Exterior g A C) :
    Exterior g (L*R*A) (‖L‖ * ‖R‖ * C) := by
  induction h with
  | @tensor L' R' hl' hr' =>
    have he : L*R*(L'*R') = L*L'*(R*R') := by
      rw [← mul_assoc,mul_assoc L,(even_comm car_line g.lr.symm hr (evenAlg_le hl')).eq,
        ← mul_assoc, mul_assoc (L*L')]
    rw [he]
    refine (tensor (mul_mem hl hl') (mul_mem hr hr')).mono ?_
    exact (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  | add _ _ i j => rw [mul_add,mul_add]; exact i.add j
  | smul z _ i => rw [mul_smul_comm,mul_left_comm]; exact i.smul z
  | mono _ h i => exact i.mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem mul (h : Exterior g A C) (k : Exterior g B D) : Exterior g (A*B) (C*D) := by
  induction h with
  | tensor hl hr => exact tensor_mul hl hr k
  | add _ _ i j => rw [add_mul,add_mul]; exact i.add j
  | smul z _ i => rw [smul_mul_assoc,mul_assoc]; exact i.smul z
  | mono _ h i => exact i.mono (mul_le_mul_of_nonneg_right h k.nonneg)

theorem comm (h : Exterior g A C) (hb : B ∈ alg annihilate g.mid) : Commute A B := by
  induction h with
  | tensor hl hr =>
    exact (even_comm car_line g.lm hl hb).mul_left (even_comm car_line g.rm hr hb)
  | add _ _ i j => exact i.add_left j
  | smul z _ i => exact i.smul_left z
  | mono _ _ i => exact i

theorem cluster_tensor (p : Model) (hl : L ∈ evenAlg annihilate g.left)
    (hr : R ∈ evenAlg annihilate g.right) (hb : B ∈ alg annihilate g.mid) :
    ‖chainCov p (L*R) B‖ ≤ 6 * rate p ^ g.n * ((‖L‖ * ‖R‖) * ‖B‖) := by
  have hs := g.sep
  have hr' : g.right ⊆ Set.Ioi (g.l + g.n - 1) := by
    intro i hi
    simp only [Gap.right,Set.mem_Ioi] at hi ⊢
    omega
  have hb' : g.mid ⊆ Set.Ioi (g.l + g.n - 1) := by
    intro i hi
    simp only [Gap.mid,Set.mem_Icc,Set.mem_Ioi] at hi ⊢
    omega
  have h₁ := chainCov_cluster p (k := g.l) (N := g.n) (evenAlg_le hl)
    (mul_mem (alg_mono hr' (evenAlg_le hr)) (alg_mono hb' hb))
    (Or.inl ⟨Set.Subset.rfl,Set.Subset.rfl⟩)
  have h₂ := chainCov_cluster p (k := g.r) (N := g.n) (evenAlg_le hr) hb
    (Or.inr ⟨Set.Subset.rfl,Set.Icc_subset_Iic_self⟩)
  have h₃ := chainCov_cluster p (k := g.l) (N := g.n) (evenAlg_le hl) (evenAlg_le hr)
    (Or.inl ⟨Set.Subset.rfl,hr'⟩)
  have he : chainCov p (L*R) B = chainCov p L (R*B) + state p L * chainCov p R B -
      chainCov p L R * state p B := by
    simp only [chainCov,mul_assoc]
    ring
  have hp := rate_pos p
  rw [he]
  refine (norm_sub_le_of_le (norm_add_le_of_le h₁ (norm_mul_le_of_le
    (norm_state_apply_le p L) h₂)) (norm_mul_le_of_le h₃ (norm_state_apply_le p B))).trans ?_
  have h := mul_le_mul_of_nonneg_left (norm_mul_le R B)
    (show 0 ≤ rate p ^ g.n * 2 * ‖L‖ by positivity)
  linarith

theorem cluster (p : Model) (h : Exterior g A C) (hb : B ∈ alg annihilate g.mid) :
    ‖chainCov p A B‖ ≤ 6 * rate p ^ g.n * (C * ‖B‖) := by
  have hp := rate_pos p
  induction h with
  | tensor hl hr => exact cluster_tensor p hl hr hb
  | @add A A' C C' _ _ i j =>
    rw [show chainCov p (A+A') B = chainCov p A B + chainCov p A' B by
      simp only [chainCov,add_mul,map_add]; ring]
    exact (norm_add_le_of_le i j).trans_eq (by ring)
  | @smul A C z _ i =>
    rw [show chainCov p (z • A) B = z * chainCov p A B by
      simp only [chainCov,smul_mul_assoc,map_smul,smul_eq_mul]; ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left i (norm_nonneg z)).trans_eq (by ring)
  | mono _ h i => exact i.trans (by gcongr)

end Exterior
end Hubbard.Line.Many

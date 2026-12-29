module

public import Hubbard.CubicReorder
import Mathlib.Tactic.FinCases

/-!
# Geometry of the averaged insertion

Each inserted site stays within twice the largest width of its barycentre.
The active layer separates the three new sites. The old gaps have enough
slack to accommodate that displacement, including at the last scale.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g K n : ℕ} {d ε a₀ D : ℝ} {lead : Bool} {σ : TripleOrder} {f : Profile m}

theorem pair_le_diameter (x : Triple) (i j : Fin 3) :
    |x i - x j| ≤ diameter (x 0) (x 1) (x 2) := by
  have h : 0 ≤ diameter (x 0) (x 1) (x 2) :=
    (abs_nonneg _).trans (le_max_right _ _)
  by_cases he : i = j
  · simpa only [he,sub_self,abs_zero] using h
  fin_cases i <;> fin_cases j <;> simp_all [diameter,le_max_iff,abs_sub_comm]
    <;> exact Or.inl (Or.inl (abs_sub_comm _ _).le)

theorem abs_sub_bary_le {x : Triple} (h : diameter (x 0) (x 1) (x 2) ≤ D) (i : Fin 3) :
    |x i - bary x| ≤ D := by
  have he (j : Fin 3) := abs_le.mp ((pair_le_diameter x i j).trans h)
  rw [bary,abs_le]
  constructor <;> linarith [he 0,he 1,he 2]

theorem avgKernel_order {x : Triple} (h : avgKernel lead σ K ε d a₀ n x ≠ 0) :
    StrictMono (x ∘ σ) := by
  simp only [avgKernel,Pi.smul_apply,smul_eq_mul,Finset.sum_apply] at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hh : x (σ 0) < x (σ 1) ∧ x (σ 1) < x (σ 2) := by
    by_contra he
    exact hj (by simp [orderedKernel,he])
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hh.1
    | exact hh.2
    | exact hh.1.trans hh.2
    | exact absurd hij (by decide)

theorem avgKernel_ranked (hε : 0 < ε) (hd : 0 < d) {x : Triple}
    (h : avgKernel lead σ K ε d a₀ n x ≠ 0)
    (i j : Fin 3) (hij : (σ.symm i).val < (σ.symm j).val) :
    x i + max (childScale K ε d n) a₀ ≤ x j := by
  have he : x i < x j := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (avgKernel_order h (show σ.symm i < σ.symm j from hij))
  have hg := (avgKernel_support (w := []) hε hd h).2.trans
    (minGap_le_pair x j i (fun he' => he.ne (congrArg x he'.symm)))
  rw [abs_of_pos (sub_pos.mpr he)] at hg
  linarith

def projectSite : InsertSites m → Option (Fin m)
  | .inl _ => none
  | .inr i => some i

theorem abs_projectSite_le (hε : 0 < ε) (hd : 0 < d) {x : InsertSites m → ℝ}
    (h : avgKernel lead σ K ε d a₀ n (firstThree x) ≠ 0) (i : InsertSites m) :
    |x i - collapse x (projectSite i)| ≤ 2*(ε*d) := by
  cases i with
  | inl i => exact abs_sub_bary_le (avgKernel_support (w := []) hε hd h).1 i
  | inr i =>
    change |x (.inr i) - x (.inr i)| ≤ _
    rw [sub_self,abs_zero]
    positivity

theorem SpanBound.insert_average (hf : SpanBound D f) (hε : 0 < ε) (hd : 0 < d) :
    SpanBound (D + 4*(ε*d)) (insertTriple (avgKernel lead σ K ε d a₀ n) f) := by
  intro x hx i j
  rw [insertTriple] at hx
  have h₁ := abs_le.mp (abs_projectSite_le hε hd (left_ne_zero_of_mul hx) i)
  have h₂ := abs_le.mp (abs_projectSite_le hε hd (left_ne_zero_of_mul hx) j)
  have h₃ := abs_le.mp (hf (collapse x) (right_ne_zero_of_mul hx) (projectSite i) (projectSite j))
  rw [abs_le]
  constructor <;> linarith

theorem Separated.insert_average (hf : Separated g (max d a₀) f) (hε : 0 < ε)
    (he : ε ≤ 1/100) (hd : 0 < d) :
    Ranked (insertedRank g σ) (max (childScale K ε d n) a₀)
      (insertTriple (avgKernel lead σ K ε d a₀ n) f) := by
  intro x hx i j hij
  rw [insertTriple] at hx
  have h := left_ne_zero_of_mul hx
  have ho := hf (collapse x) (right_ne_zero_of_mul hx)
  have hs := avgKernel_support (w := []) hε hd h
  have h₀ := hs.2.trans ((minGap_le_diameter ..).trans hs.1)
  have hgap : 2*(ε*d) + max (childScale K ε d n) a₀ ≤ max d a₀ := by
    apply le_trans _ (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right he hd.le]
  have hb (i : Fin 3) : - (2*(ε*d)) ≤ x (.inl i) - collapse x none ∧
      x (.inl i) - collapse x none ≤ 2*(ε*d) :=
    abs_le.mp (abs_projectSite_le hε hd h (.inl i))
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [insertedRank,Nat.add_lt_add_iff_left] at hij
      exact avgKernel_ranked hε hd h i j hij
    | inr j =>
      simp only [insertedRank] at hij
      have hj : ¬ j.val < g := by split at hij <;> omega
      have h₁ : collapse x none + max d a₀ ≤ x (.inr j) := by
        have hh := ho.2 j
        rw [ite_eq_right hj] at hh
        exact hh
      linarith [hb i]
  | inr i =>
    cases j with
    | inl j =>
      simp only [insertedRank] at hij
      have hi : i.val < g := by split at hij <;> omega
      have h₁ : x (.inr i) + max d a₀ ≤ collapse x none := by
        have hh := ho.2 i
        rw [ite_eq_left hi] at hh
        exact hh
      linarith [hb j]
    | inr j =>
      simp only [insertedRank] at hij
      have hi : i < j := by split_ifs at hij <;> omega
      have h₁ : x (.inr i) + max d a₀ ≤ x (.inr j) := ho.1 i j hi
      linarith [mul_pos hε hd]

def childProfile (hg : g ≤ m) (σ : TripleOrder) (q : InsertSites m) (lead : Bool)
    (K : ℕ) (ε d a₀ : ℝ) (n : ℕ) (f : Profile m) : Profile (m+2) :=
  rename (childEquiv hg σ q) (insertTriple (avgKernel lead σ K ε d a₀ n) f)

theorem Stationary.childProfile (hf : Stationary f) (hg : g ≤ m) (q : InsertSites m) :
    Stationary (Cubic.childProfile hg σ q lead K ε d a₀ n f) :=
  ((Stationary.insertTriple (avgKernel_translate lead σ K ε d a₀ n) hf).rename
    (childEquiv hg σ q))

theorem SpanBound.childProfile (hf : SpanBound D f) (hε : 0 < ε) (hd : 0 < d)
    (hg : g ≤ m) (q : InsertSites m) :
    SpanBound (D + 4*(ε*d)) (Cubic.childProfile hg σ q lead K ε d a₀ n f) :=
  (hf.insert_average hε hd).rename (childEquiv hg σ q)

theorem Separated.childProfile (hf : Separated g (max d a₀) f)
    (hε : 0 < ε) (he : ε ≤ 1/100) (hd : 0 < d) (hg : g ≤ m) (q : InsertSites m) :
    Separated (insertedRank g σ q) (max (childScale K ε d n) a₀)
      (Cubic.childProfile hg σ q lead K ε d a₀ n f) :=
  (hf.insert_average hε he hd).child hg q

end Hubbard.Line.Cubic

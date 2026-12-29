module

public import Hubbard.CubicBranch
public import Hubbard.CubicFarSplit
public import Hubbard.CubicSortWord

/-!
# Spin directions and the common normalization of the child terms

Every axis change has two occurrences of its transverse component.
Their two signs cancel. For an old derivative the extra inverse square
root cancels precisely one of the three spin normalizations.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {m : ℕ} {x y z : ℤ}

theorem scale_cancel (p : Model) :
    (branchCost p : ℂ) * oldScale p * oldScale p = scale p := by
  have hb : (Real.sqrt (absMass p) : ℂ)^2 = (absMass p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (absMass_pos p).le
  have hn : (Real.sqrt (absMass p) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (absMass_pos p)).ne'
  rw [branchCost_cast,← hb,oldScale]
  field_simp

theorem normalize_two (p : Model) (A : Fin 3 → Axis) (a : Fin m → Axis)
    (x y z : ℤ) (t : OldSites m) :
    scale p • project p (currentAxis (A 0) x * spinAxis (A 1) y * spinAxis (A 2) z *
      spinWord p a none t) =
    (branchCost p : ℂ) • relativeWord p (Sum.elim A a) (.inl 0) x y z t := by
  have he : (Sum.elim A a) ∘ Sum.inr = a := rfl
  simp only [relativeWord,insertFactor,projectSite,he,Sum.elim_inl,Sum.inl.injEq,
    show (1:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 0 by decide,ite_false,ite_true,oldSpin,
    smul_mul_assoc,mul_smul_comm,map_smul,smul_smul,← mul_assoc,scale_cancel]

theorem normalize_three (p : Model) (A : Fin 3 → Axis) (a : Fin m → Axis) (i : Fin m)
    (x y z : ℤ) (t : OldSites m) :
    oldScale p • scale p • project p (spinAxis (A 0) x * spinAxis (A 1) y *
      spinAxis (A 2) z * spinWord p a (some i) t) =
    (branchCost p : ℂ) • relativeWord p (Sum.elim A a) (.inr i) x y z t := by
  have he : (Sum.elim A a) ∘ Sum.inr = a := rfl
  simp only [relativeWord,insertFactor,projectSite,he,Sum.elim_inl,reduceCtorEq,
    ite_false,oldSpin,smul_mul_assoc,mul_smul_comm,map_smul,smul_smul,← mul_assoc,scale_cancel]
  rw [mul_comm (oldScale p)]

def newProduct (last : Bool) (x y z : ℤ) :=
  if last then COp y z * currentAxis .y x else JSOp x y * spinAxis .y z

def jj (A : Fin 3 → Axis) (x y z : ℤ) :=
  currentAxis (A 0) x * spinAxis (A 1) y * spinAxis (A 2) z

def ss (A : Fin 3 → Axis) (x y z : ℤ) :=
  spinAxis (A 0) x * spinAxis (A 1) y * spinAxis (A 2) z

theorem orient_y (b : Axis) (x : ℤ) :
    orient b (spinAxis .y x) =
      if b = .x then spinAxis (otherAxis b) x else -spinAxis (otherAxis b) x := by
  cases b
  · rfl
  · exact (covariant_spinAxis x).py
  · exact (covariant_spinAxis x).sy

theorem orient_current_y (b : Axis) (x : ℤ) :
    orient b (currentAxis .y x) =
      if b = .x then currentAxis (otherAxis b) x else -currentAxis (otherAxis b) x := by
  cases b
  · rfl
  · exact (covariant_currentAxis x).py
  · exact (covariant_currentAxis x).sy

theorem orient_new (last : Bool) (b : Axis)
    (hy : y ≠ x) (hy' : y ≠ x+1) (hz : z ≠ x) (hz' : z ≠ x+1) :
    orient b (newProduct last x y z) =
      jj (components last false b) x y z - jj (components last true b) x y z := by
  have he : COp y z * currentAxis .y x = currentAxis .y x * COp y z := by
    rw [COp_eq_axis]
    exact (((current_spin_comm hy hy' _ _).mul_right (current_spin_comm hz hz' _ _)).sub_right
      ((current_spin_comm hy hy' _ _).mul_right (current_spin_comm hz hz' _ _))).symm.eq
  unfold newProduct
  rw [he]
  cases last <;> by_cases h : b = .x <;> simp [COp_eq_axis,JSOp_eq_axis,jj,
    components,map_mul,map_sub,orient_current,orient_spin,orient_current_y,orient_y,
    h,sub_mul,mul_sub,mul_assoc]

theorem orient_old (b : Axis) (x y z : ℤ) :
    orient b (COp x y * spinAxis .y z) =
      ss (components false false b) x y z - ss (components false true b) x y z := by
  by_cases h : b = .x <;> simp [COp_eq_axis,ss,components,map_mul,map_sub,orient_spin,
    orient_y,h,sub_mul,mul_assoc]

def newWord (p : Model) (b : Axis) (a : Fin m → Axis) (last neg : Bool) :=
  relativeWord p (Sum.elim (components last neg b) a) (.inl 0)

def oldWord (p : Model) (b : Axis) (a : Fin m → Axis) (i : Fin m) (neg : Bool) :=
  relativeWord p (Sum.elim (components false neg b) a) (.inr i)

theorem new_components (p : Model) (b : Axis) (a : Fin m → Axis)
    (last : Bool) (t : OldSites m)
    (hy : y ≠ x) (hy' : y ≠ x+1) (hz : z ≠ x) (hz' : z ≠ x+1) :
    scale p • attach p b a none (newProduct last x y z) t =
      ∑ n : Bool, ((branchCost p * component n : ℝ):ℂ) • newWord p b a last n x y z t := by
  rw [attach,orient_new last b hy hy' hz hz',sub_mul,map_sub,smul_sub,jj,jj,
    normalize_two,normalize_two,Fintype.sum_bool]
  simp [component,newWord,sub_eq_add_neg,add_comm]

theorem old_components (p : Model) (b : Axis) (a : Fin m → Axis) (i : Fin m)
    (x y z : ℤ) (t : OldSites m) :
    oldScale p • scale p • attach p b a (some i) (COp x y * spinAxis .y z) t =
      ∑ n : Bool, ((branchCost p * component n : ℝ):ℂ) • oldWord p b a i n x y z t := by
  rw [attach,orient_old,sub_mul,map_sub,smul_sub,smul_sub,ss,ss,
    normalize_three,normalize_three,Fintype.sum_bool]
  simp [component,oldWord,sub_eq_add_neg,add_comm]

end Hubbard.Line.Cubic

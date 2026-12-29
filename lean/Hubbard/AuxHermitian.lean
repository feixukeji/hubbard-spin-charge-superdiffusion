module

public import Hubbard.AuxEnds

/-!
# Hermitian parts in the auxiliary basis

`reflect` takes the physical adjoint in each of the four real basis
directions `1,e₁,e₂,e₃`. In matrix coordinates this exchanges both
indices and changes the signs of the off-diagonal entries.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxHermitian
open AuxSplit AuxPhysical AuxEnds

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def reflect (X : Mat A) : Mat A :=
  !![star (X 1 1), -star (X 1 0); -star (X 0 1), star (X 0 0)]

def herm (X : Mat A) : Mat A := (1/2:ℂ) • (X + reflect X)

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_add (X Y : Mat A) : reflect (X + Y) = reflect X + reflect Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect,add_comm]

theorem reflect_smul (z : ℂ) (X : Mat A) : reflect (z • X) = star z • reflect X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_reflect (X : Mat A) : reflect (reflect X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

omit [StarModule ℂ A] in
theorem reflect_scalar (x : A) : reflect (scalar x) = scalar (star x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect,scalar]

theorem reflect_aux (x : Vec A) : reflect (aux x) = aux (star x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect,aux,twiceAux,Complex.conj_I] <;> module

theorem reflect_herm (X : Mat A) : reflect (herm X) = herm X := by
  rw [herm,reflect_smul,reflect_add,reflect_reflect,add_comm (reflect X)]
  simp

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem trace_self {X : Mat A} (h : reflect X = X) :
    star (Matrix.trace X) = Matrix.trace X := by
  have he : Matrix.trace (reflect X) = star (Matrix.trace X) := by
    simp [Matrix.trace,Fin.sum_univ_two,reflect,add_comm]
  exact he.symm.trans (congrArg Matrix.trace h)

def Apart (X Y : Mat A) := ∀ i j k l, Commute (X i j) (Y k l)

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_mul {X Y : Mat A} (h : Apart X Y) :
    reflect (X*Y) = reflect X * reflect Y := by
  have he (i j k l : Fin 2) : star (Y k l) * star (X i j) = star (X i j) * star (Y k l) :=
    (star_mul _ _).symm.trans ((congrArg star (h i j k l).eq).trans (star_mul ..))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect,Matrix.mul_apply,Fin.sum_univ_two,he] <;> abel

omit [StarModule ℂ A] in
theorem herm_fixed {X : Mat A} (hx : reflect X = X) : herm X = X := by
  rw [herm,hx]
  module

omit [StarModule ℂ A] in
theorem herm_mul {X Y : Mat A} (h : Apart X Y) (ha : reflect X = X ∨ reflect Y = Y) :
    herm (X*Y) = herm X * herm Y := by
  rcases ha with hx | hy
  · rw [herm_fixed hx,herm,reflect_mul h,hx,herm,mul_smul_comm,mul_add]
  · rw [herm_fixed hy,herm,reflect_mul h,hy,herm,smul_mul_assoc,add_mul]

omit [StarModule ℂ A] in
theorem herm_sum {ι : Type*} (s : Finset ι) (f : ι → Mat A) :
    herm (∑ i ∈ s, f i) = ∑ i ∈ s, herm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,herm]
    have h : reflect (0 : Mat A) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [reflect]
    rw [h,zero_add,smul_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih,herm,reflect_add,add_add_add_comm,smul_add]
    rfl

omit [StarModule ℂ A] in
/-- At a total degree below four, one factor still has degree at most one. -/
theorem herm_convolution (X Y : ℕ → Mat A) (k : ℕ) (hk : k ≤ 3)
    (h : ∀ i j, i+j = k → Apart (X i) (Y j))
    (hx : ∀ i, i ≤ 1 → reflect (X i) = X i) (hy : ∀ i, i ≤ 1 → reflect (Y i) = Y i) :
    herm (∑ i ∈ Finset.range (k+1), X i * Y (k-i)) =
      ∑ i ∈ Finset.range (k+1), herm (X i) * herm (Y (k-i)) := by
  rw [herm_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  refine herm_mul (h i (k-i) (by omega)) ?_
  rcases le_or_gt i 1 with he|he
  · exact Or.inl (hx _ he)
  · exact Or.inr (hy _ (by omega))

theorem reflect_deriv {K : A} (hK : star K = K) (X : Mat A) :
    reflect (matrixDeriv K X) = matrixDeriv K (reflect X) := by
  have hd (x : A) : star (AuxEnds.deriv K x) = AuxEnds.deriv K (star x) := by
    rw [deriv_apply,deriv_apply,Ring.lie_def,Ring.lie_def,star_smul,star_sub,star_mul,star_mul,
      hK,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect,matrixDeriv_apply,hd]

theorem herm_deriv {K : A} (hK : star K = K) (X : Mat A) :
    herm (matrixDeriv K X) = matrixDeriv K (herm X) := by
  rw [herm,reflect_deriv hK,herm,map_smul,map_add]

variable {ι : Type*} (c : ι → Spin → A)

theorem spin_fixed (i : ι) : star (S c i) = S c i := by
  funext a
  fin_cases a <;> simp [S,bilinear,Yangian.E,Complex.conj_I] <;> module

theorem low_fixed (I : Finset ι) (Y : Vec A) (k : ℕ) (hk : k ≤ 1) :
    reflect (T (M c I) Y k) = T (M c I) Y k := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl
  · rw [T]
    simpa using reflect_scalar (1:A)
  · rw [T,reflect_aux,M,star_sum]
    simp only [spin_fixed]

end Hubbard.AuxHermitian

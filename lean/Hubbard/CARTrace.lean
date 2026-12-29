module

public import Hubbard.CARTraceCore
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Ring

/-!
# Factorisation and representation independence of the CAR trace

The two Majorana letters at a mode are taken to be `a + a*` and `a - a*`.
Their squares are scalars and distinct letters anticommute.  A reflection
followed by fermion parity negates any chosen letter while fixing all the
others.  These operations determine the normalized trace of every word.
Applying this in a product algebra compares boxes of different dimensions.
-/

@[expose] public section
noncomputable section
namespace Hubbard.CARTrace

open Unitary

section Words

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {c : ι → Spin → A} {S : Set ι}

private abbrev Letter (ι : Type*) := ι × Spin × Bool

private def m (c : ι → Spin → A) (u : Letter ι) : A :=
  if u.2.2 then c u.1 u.2.1 - star (c u.1 u.2.1)
  else c u.1 u.2.1 + star (c u.1 u.2.1)

omit [StarModule ℂ A] in
private lemma annihilator_square (hc : CAR c) (i : ι) (s : Spin) :
    c i s * c i s = 0 := by
  calc c i s * c i s = (1/2 : ℂ) • (c i s * c i s + c i s * c i s) := by module
    _ = 0 := by rw [show c i s * c i s + c i s * c i s = 0 from hc.aa .., smul_zero]

omit [StarModule ℂ A] in
private lemma m_unitary (hc : CAR c) (u : Letter ι) : m c u ∈ unitary A := by
  obtain ⟨x,s,b⟩ := u
  have hn := annihilator_square hc x s
  have hn' : star (c x s) * star (c x s) = 0 := by simpa using congrArg star hn
  have ha : c x s * star (c x s) + star (c x s) * c x s = 1 := hc.diag x s
  rw [Unitary.mem_iff]
  cases b <;> simp [m, star_sub, star_add, mul_add, add_mul, mul_sub, sub_mul,
    hn, hn', ha, add_comm]

omit [StarModule ℂ A] in
private lemma m_square (hc : CAR c) (u : Letter ι) :
    m c u * m c u = 1 ∨ m c u * m c u = -1 := by
  have h := star_mul_self_of_mem (m_unitary hc u)
  obtain ⟨x,s,b⟩ := u
  cases b
  · left
    simpa [m, add_comm] using h
  · right
    have hs : star (m c (x,s,true)) = -m c (x,s,true) := by simp [m]
    rw [hs, neg_mul] at h
    simpa only [neg_neg] using congrArg Neg.neg h

omit [StarModule ℂ A] in
private lemma m_swap (hc : CAR c) {u v : Letter ι} (hn : u ≠ v) :
    m c u * m c v = -(m c v * m c u) := by
  obtain ⟨x,s,b⟩ := u
  obtain ⟨y,t,b'⟩ := v
  by_cases he : x = y ∧ s = t
  · obtain ⟨rfl,rfl⟩ := he
    have hz := annihilator_square hc x s
    have hz' : star (c x s) * star (c x s) = 0 := by simpa using congrArg star hz
    cases b <;> cases b' <;>
      simp [m, add_mul, mul_add, sub_mul, mul_sub, hz, hz'] at hn ⊢ <;> abel
  · have hne := not_and_or.mp he
    have h₁ : c x s * c y t = -(c y t * c x s) := eq_neg_of_add_eq_zero_left (hc.aa ..)
    have h₂ : c x s * star (c y t) = -(star (c y t) * c x s) :=
      eq_neg_of_add_eq_zero_left (hc.off _ _ _ _ hne)
    have h₃ : star (c x s) * c y t = -(c y t * star (c x s)) :=
      eq_neg_of_add_eq_zero_right (hc.off _ _ _ _ (hne.imp Ne.symm Ne.symm))
    have h₄ : star (c x s) * star (c y t) = -(star (c y t) * star (c x s)) :=
      eq_neg_of_add_eq_zero_left (hc.cc ..)
    cases b <;> cases b' <;>
      simp [m, add_mul, mul_add, sub_mul, mul_sub, h₁, h₂, h₃, h₄] <;> abel

omit [StarModule ℂ A] in
private lemma gen_eq (c : ι → Spin → A) (x : ι) (s : Spin) :
    c x s = (1/2 : ℂ) • (m c (x,s,false) + m c (x,s,true)) := by
  simp only [m, Bool.false_eq_true, ite_false, ite_true]
  module

omit [StarModule ℂ A] in
private lemma reflect_one [Fintype ι] (hc : CAR c) (u : Letter ι) :
    ∃ w : unitary A,
      conjStarAlgAut ℂ A w (m c u) = -m c u ∧
      ∀ v : Letter ι, u ≠ v → conjStarAlgAut ℂ A w (m c v) = m c v := by
  obtain ⟨p,hp⟩ := hc.parity_unitary
  have hneg (v : Letter ι) : conjStarAlgAut ℂ A p (m c v) = -m c v := by
    unfold m
    split <;>
      simp only [map_sub, map_add, map_star, hp, star_neg] <;> abel
  let r : unitary A := ⟨m c u, m_unitary hc u⟩
  have hr := mul_star_self_of_mem (m_unitary hc u)
  refine ⟨p*r, ?_, ?_⟩
  · rw [conjStarAlgAut_mul_apply, conjStarAlgAut_apply]
    change conjStarAlgAut ℂ A p (m c u * m c u * star (m c u)) = _
    rw [mul_assoc, hr, mul_one, hneg]
  · intro v hv
    rw [conjStarAlgAut_mul_apply, conjStarAlgAut_apply]
    change conjStarAlgAut ℂ A p (m c u * m c v * star (m c u)) = _
    rw [m_swap hc hv, neg_mul, mul_assoc, hr, mul_one, map_neg, hneg, neg_neg]

private def word (c : ι → Spin → A) (l : List (Letter ι)) : A :=
  (l.map (m c)).prod

private def Uses (S : Set ι) (l : List (Letter ι)) : Prop := ∀ u ∈ l, u.1 ∈ S

omit [StarModule ℂ A] [Algebra ℂ A] in
private lemma word_cons (c : ι → Spin → A) (u : Letter ι) (l : List (Letter ι)) :
    word c (u::l) = m c u * word c l := List.prod_cons

omit [StarModule ℂ A] [Algebra ℂ A] in
private lemma word_append (c : ι → Spin → A) (l l' : List (Letter ι)) :
    word c (l ++ l') = word c l * word c l' := by simp only [word, List.map_append, List.prod_append]

private lemma uses_cons (S : Set ι) (u : Letter ι) (l : List (Letter ι)) :
    Uses S (u::l) ↔ u.1 ∈ S ∧ Uses S l := by simp [Uses]

private lemma uses_append (S : Set ι) (l l' : List (Letter ι)) :
    Uses S (l ++ l') ↔ Uses S l ∧ Uses S l' := by simp [Uses, or_imp, forall_and]

/- Eliminate a repeated first letter, keeping the sign explicit. -/
omit [StarModule ℂ A] in
private lemma shorten (hc : CAR c) (u : Letter ι) (l : List (Letter ι))
    (hm : u ∈ l) (hs : Uses S l) :
    ∃ r : List (Letter ι), r.length ≤ l.length ∧ Uses S r ∧
      (m c u * word c l = word c r ∨ m c u * word c l = -word c r) := by
  induction l with
  | nil => simp at hm
  | cons v l ih =>
    rw [uses_cons] at hs
    rw [word_cons]
    by_cases hv : u = v
    · subst v
      refine ⟨l, by simp, hs.2, ?_⟩
      rw [← mul_assoc]
      rcases m_square hc u with h | h <;> simp [h]
    · have hm' : u ∈ l := (List.mem_cons.mp hm).resolve_left hv
      obtain ⟨r,hr,he,heq⟩ := ih hm' hs.2
      refine ⟨v :: r, by simpa using hr, (uses_cons ..).mpr ⟨hs.1, he⟩, ?_⟩
      rw [word_cons, ← mul_assoc, m_swap hc hv, neg_mul, mul_assoc]
      rcases heq with h | h <;> simp [h]

/-- Formal finite linear combinations of words. -/
private inductive Expansion (c : ι → Spin → A) (S : Set ι) : A → Prop
  | atom (l : List (Letter ι)) (hl : Uses S l) : Expansion c S (word c l)
  | add {X Y : A} : Expansion c S X → Expansion c S Y → Expansion c S (X + Y)
  | scale (z : ℂ) {X : A} : Expansion c S X → Expansion c S (z • X)

namespace Expansion
variable {X Y : A}

omit [StarModule ℂ A] in
private lemma single (c : ι → Spin → A) {u : Letter ι} (hu : u.1 ∈ S) :
    Expansion c S (m c u) := by
  simpa [word] using (atom (c := c) (S := S) [u] (by simpa [Uses] using hu))

omit [StarModule ℂ A] in
private lemma one (c : ι → Spin → A) (S : Set ι) : Expansion c S 1 :=
  atom [] (by simp [Uses])

omit [StarModule ℂ A] in
private lemma neg (hx : Expansion c S X) : Expansion c S (-X) := by
  simpa using scale (-1 : ℂ) hx

omit [StarModule ℂ A] in
private lemma mul (hx : Expansion c S X) (hy : Expansion c S Y) : Expansion c S (X * Y) := by
  induction hx with
  | atom l hl =>
    induction hy with
    | atom r hr =>
      rw [← word_append]
      exact atom _ ((uses_append ..).mpr ⟨hl, hr⟩)
    | add _ _ hu hv =>
      rw [mul_add]
      exact hu.add hv
    | scale z _ hu =>
      rw [Algebra.mul_smul_comm]
      exact scale z hu
  | add _ _ hu hv =>
    rw [add_mul]
    exact hu.add hv
  | scale z _ hu =>
    rw [Algebra.smul_mul_assoc]
    exact scale z hu

private lemma adjoint (hx : Expansion c S X) : Expansion c S (star X) := by
  induction hx with
  | atom l hl =>
    induction l with
    | nil => simpa [word] using one c S
    | cons u l ih =>
      rw [uses_cons] at hl
      rw [word_cons, star_mul]
      refine (ih hl.2).mul ?_
      have ha := single c (u := u) hl.1
      obtain ⟨x,s,b⟩ := u
      cases b
      · simpa [m, add_comm] using ha
      · simpa [m] using ha.neg
  | add _ _ hu hv =>
    rw [star_add]
    exact hu.add hv
  | scale z _ hu =>
    rw [star_smul]
    exact scale _ hu

private lemma of_mem (hx : X ∈ alg c S) : Expansion c S X := by
  unfold alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,hi,s,rfl⟩ := hx
    rw [gen_eq c i s]
    exact scale _ ((single c (u := (i,s,false)) hi).add (single c (u := (i,s,true)) hi))
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact scale z (one c S)
  | add _ _ _ _ hu hv => exact hu.add hv
  | mul _ _ _ _ hu hv => exact hu.mul hv
  | star _ _ hu => exact hu.adjoint
end Expansion

omit [StarModule ℂ A] in
private lemma word_fixed (w : unitary A) (u : Letter ι)
    (hf : ∀ v : Letter ι, u ≠ v → conjStarAlgAut ℂ A w (m c v) = m c v)
    {l : List (Letter ι)} (hn : u ∉ l) :
    conjStarAlgAut ℂ A w (word c l) = word c l := by
  induction l with
  | nil => exact map_one _
  | cons v l ih =>
    rw [List.mem_cons, not_or] at hn
    rw [word_cons, map_mul, hf v hn.1, ih hn.2]

private lemma alg_fixed (w : unitary A) (u : Letter ι)
    (hf : ∀ v : Letter ι, u ≠ v → conjStarAlgAut ℂ A w (m c v) = m c v)
    (hn : u.1 ∉ S) {Y : A} (hy : Y ∈ alg c S) :
    conjStarAlgAut ℂ A w Y = Y := by
  replace hy := Expansion.of_mem hy
  induction hy with
  | atom l hl => exact word_fixed w u hf fun h => hn (hl u h)
  | add _ _ hu hv => rw [map_add, hu, hv]
  | scale z _ hu => rw [map_smul, hu]

/-- A linear functional invariant under local sign flips is determined on
the generated star algebra by its value on the identity. -/
private lemma zero_of_invariant [Fintype ι] (hc : CAR c) (f : A →ₗ[ℂ] ℂ)
    (hf : f 1 = 0)
    (hi : ∀ (u : Letter ι), u.1 ∈ S → ∀ (w : unitary A),
      (∀ v : Letter ι, u ≠ v → conjStarAlgAut ℂ A w (m c v) = m c v) →
      ∀ X, f (conjStarAlgAut ℂ A w X) = f X)
    {X : A} (hx : X ∈ alg c S) : f X = 0 := by
  have aux (n : ℕ) (l : List (Letter ι)) (hs : Uses S l) (hn : l.length ≤ n) :
      f (word c l) = 0 := by
    induction n generalizing l with
    | zero =>
      have he : l = [] := by simpa using hn
      subst l
      exact hf
    | succ n ih =>
      cases l with
      | nil => exact hf
      | cons u l =>
        rw [uses_cons] at hs
        have hlen : l.length ≤ n := by simpa using hn
        by_cases h : u ∈ l
        · obtain ⟨r,hr,he,heq⟩ := shorten hc u l h hs.2
          have h0 := ih r he (hr.trans hlen)
          rw [word_cons]
          rcases heq with h | h <;> simp [h, h0]
        · obtain ⟨w,hw,hw'⟩ := reflect_one hc u
          have h0 := hi u hs.1 w hw' (word c (u::l))
          rw [word_cons, map_mul, hw, word_fixed w u hw' h, neg_mul, map_neg] at h0
          rw [word_cons]
          exact neg_eq_self.mp h0
  replace hx := Expansion.of_mem hx
  induction hx with
  | atom l hl => exact aux _ l hl le_rfl
  | add _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | scale z _ hu => rw [map_smul, hu, smul_zero]

end Words
section Trace

variable {ι N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  {c : ι → Spin → Matrix N N ℂ} {d : ι → Spin → Matrix M M ℂ} {S T : Set ι}

private lemma tau_conj_aux {u v : Matrix N N ℂ} (h : v * u = 1) (X : Matrix N N ℂ) :
    tau (u * X * v) = tau X := by
  rw [tau, Matrix.trace_mul_cycle, h, one_mul, tau]

theorem tau_conj (w : unitary (Matrix N N ℂ)) (X : Matrix N N ℂ) :
    tau (conjStarAlgAut ℂ _ w X) = tau X :=
  tau_conj_aux (star_mul_self_of_mem w.property) X

variable [Fintype ι] [Nonempty N]

/-- For disjoint sets of sites the normalized matrix trace is a product
state, including for observables of nontrivial fermion parity. -/
theorem tau_mul {X Y : Matrix N N ℂ} (hc : CAR c) (hd : Disjoint S T)
    (hx : X ∈ alg c S) (hy : Y ∈ alg c T) : tau (X * Y) = tau X * tau Y := by
  let f : Matrix N N ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => tau (Z * Y) - tau Z * tau Y
      map_add' := by
        intro Z W
        rw [add_mul, tau_add, tau_add, add_mul]
        ring
      map_smul' := by
        intro z Z
        rw [Algebra.smul_mul_assoc, tau_smul, tau_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  apply sub_eq_zero.mp
  change f X = 0
  refine zero_of_invariant hc f ?_ ?_ hx
  · change tau (1 * Y) - tau (1 : Matrix N N ℂ) * tau Y = 0
    rw [one_mul, tau_one, one_mul, sub_self]
  · intro u hu w hw Z
    have hfix := alg_fixed w u hw (Set.disjoint_left.mp hd hu) hy
    change tau (conjStarAlgAut ℂ _ w Z * Y) - tau (conjStarAlgAut ℂ _ w Z) * tau Y =
      tau (Z * Y) - tau Z * tau Y
    have hprod : conjStarAlgAut ℂ _ w (Z * Y) = conjStarAlgAut ℂ _ w Z * Y := by
      rw [map_mul, hfix]
    rw [← hprod, tau_conj, tau_conj]

omit [DecidableEq N] in
lemma tau_ratio (U X : Matrix N N ℂ) : tau (U * X) / tau U = (U * X).trace / U.trace :=
  div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _ _

omit [DecidableEq N] [Nonempty N] in
private lemma move_factor {U V X Y : Matrix N N ℂ} (hcomm : Commute V X) :
    U * V * (X * Y) = (U * X) * (V * Y) := by
  simp only [← mul_assoc]
  rw [mul_assoc U V X, hcomm.eq, mul_assoc U X V]

/-- The unnormalised covariance numerator is exactly zero for a product
weight at a cut, provided the right factor commutes with the left test. -/
theorem trace_factor {U V X Y : Matrix N N ℂ}
    (hc : CAR c) (hd : Disjoint S T)
    (hu : U ∈ alg c S) (hv : V ∈ alg c T) (hx : X ∈ alg c S) (hy : Y ∈ alg c T)
    (hcomm : Commute V X) :
    (U*V*(X*Y)).trace * (U*V).trace = (U*V*X).trace * (U*V*Y).trace := by
  have hxv : U * V * X = U * X * V := by rw [mul_assoc, hcomm.eq, mul_assoc]
  have H : tau (U*V*(X*Y)) * tau (U*V) = tau (U*V*X) * tau (U*V*Y) := by
    rw [move_factor hcomm, hxv, mul_assoc U V Y, tau_mul hc hd (mul_mem hu hx) (mul_mem hv hy),
      tau_mul hc hd hu hv, tau_mul hc hd (mul_mem hu hx) hv, tau_mul hc hd hu (mul_mem hv hy)]
    ring
  unfold tau at H
  rw [div_mul_div_comm, div_mul_div_comm] at H
  have hN : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (div_left_inj₀ (mul_ne_zero hN hN)).mp H

/-- Removing the independent exterior weight leaves the left expectation
unchanged.  No inverse of a reduced density matrix is needed. -/
theorem trace_ratio_left {U V X : Matrix N N ℂ}
    (hc : CAR c) (hd : Disjoint S T)
    (hu : U ∈ alg c S) (hv : V ∈ alg c T) (hx : X ∈ alg c S)
    (hcomm : Commute V X) (hne : (U*V).trace ≠ 0) :
    (U*V*X).trace / (U*V).trace = (U*X).trace / U.trace := by
  have hτ : tau (U*V) ≠ 0 := div_ne_zero hne (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [tau_mul hc hd hu hv] at hτ
  have hv' : tau V ≠ 0 := right_ne_zero_of_mul hτ
  have hxv : U * V * X = U * X * V := by rw [mul_assoc, hcomm.eq, mul_assoc]
  rw [← tau_ratio, ← tau_ratio, hxv, tau_mul hc hd (mul_mem hu hx) hv, tau_mul hc hd hu hv,
    mul_div_mul_right _ _ hv']

variable [Nonempty M] {X : Matrix N N ℂ} {Y : Matrix M M ℂ}

/-- Changing the representation, including the dimension of the ambient box,
does not change the normalized trace of a common expression. -/
theorem Matches.tau_eq (h : Matches c d S X Y) (hc : CAR c) (hd : CAR d) :
    tau X = tau Y := by
  let p := fun i s => (c i s, d i s)
  have hp : CAR p := by
    constructor
    · intro i s j t
      exact Prod.ext (hc.aa i s j t) (hd.aa i s j t)
    · intro i s
      exact Prod.ext (hc.diag i s) (hd.diag i s)
    · intro i s j t hne
      exact Prod.ext (hc.off i s j t hne) (hd.off i s j t hne)
  let f : (Matrix N N ℂ × Matrix M M ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun Z => tau Z.1 - tau Z.2
      map_add' := by
        intro Z W
        simp only [Prod.fst_add, Prod.snd_add, tau_add]
        ring
      map_smul' := by
        intro z Z
        simp only [Prod.smul_fst, Prod.smul_snd, tau_smul, RingHom.id_apply, smul_eq_mul, mul_sub] }
  apply sub_eq_zero.mp
  change f (X,Y) = 0
  refine zero_of_invariant hp f ?_ ?_ (S := S) h
  · change tau (1 : Matrix N N ℂ) - tau (1 : Matrix M M ℂ) = 0
    rw [tau_one, tau_one, sub_self]
  · intro _ _ w _ Z
    have hw := star_mul_self_of_mem w.property
    change tau ((w.val).1 * Z.1 * (Star.star w.val).1) - tau ((w.val).2 * Z.2 * (Star.star w.val).2) =
      tau Z.1 - tau Z.2
    exact congrArg₂ (· - ·)
      (tau_conj_aux (u := w.val.1) (v := (Star.star w.val).1) (congrArg Prod.fst hw) Z.1)
      (tau_conj_aux (u := w.val.2) (v := (Star.star w.val).2) (congrArg Prod.snd hw) Z.2)

variable {U : Matrix N N ℂ} {V : Matrix M M ℂ}

theorem Matches.trace_ratio_eq (hU : Matches c d S U V) (hX : Matches c d S X Y)
    (hc : CAR c) (hd : CAR d) :
    (U*X).trace / U.trace = (V*Y).trace / V.trace := by
  rw [← tau_ratio, ← tau_ratio, (hU.mul hX).tau_eq hc hd, hU.tau_eq hc hd]

theorem Matches.gibbs_eq (hU : Matches c d S U V) (hX : Matches c d S X Y)
    (hc : CAR c) (hd : CAR d) (β : ℝ) :
    Thermal.gibbs β U X = Thermal.gibbs β V Y :=
  (hU.smul (-(β : ℂ))).exp.trace_ratio_eq hX hc hd

theorem Matches.corr_eq {X' : Matrix N N ℂ} {Y' : Matrix M M ℂ}
    (hU : Matches c d S U V) (hX : Matches c d S X Y) (hX' : Matches c d S X' Y')
    (hc : CAR c) (hd : CAR d) (β t : ℝ) :
    Thermal.corr β t U X X' = Thermal.corr β t V Y Y' := by
  have hE := ((hU.smul (Complex.I * (t : ℂ))).exp.mul hX').mul
    (hU.smul (-Complex.I * (t : ℂ))).exp
  exact hU.gibbs_eq (hX.mul hE) hc hd β

open scoped ComplexOrder in
private lemma tau_faithful {Z : Matrix N N ℂ} (hz : tau (star Z * Z) = 0) : Z = 0 := by
  rw [tau, Matrix.star_eq_conjTranspose, div_eq_zero_iff] at hz
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (hz.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- The correspondence is single-valued, by faithfulness of the matrix trace. -/
theorem Matches.unique_right {Y' : Matrix M M ℂ} (h : Matches c d S X Y)
    (h' : Matches c d S X Y') (hc : CAR c) (hd : CAR d) : Y = Y' := by
  have h0 := ((h.sub h').star.mul (h.sub h')).tau_eq hc hd
  rw [sub_self, mul_zero, tau, Matrix.trace_zero, zero_div] at h0
  exact sub_eq_zero.mp (tau_faithful h0.symm)

theorem Matches.unique_left {X' : Matrix N N ℂ} (h : Matches c d S X Y)
    (h' : Matches c d S X' Y) (hc : CAR c) (hd : CAR d) : X = X' := by
  have h0 := ((h.sub h').star.mul (h.sub h')).tau_eq hc hd
  rw [sub_self, mul_zero, show tau (0 : Matrix M M ℂ) = 0 by simp [tau]] at h0
  exact sub_eq_zero.mp (tau_faithful h0)

open scoped Matrix.Norms.L2Operator

/-- Both projections of the common local algebra are faithful, hence
isometric for the operator norms in the two boxes. -/
theorem Matches.norm_eq (h : Matches c d S X Y) (hc : CAR c) (hd : CAR d) :
    ‖X‖ = ‖Y‖ := by
  let E := alg (fun i s => (c i s, d i s)) S
  have hE : IsClosed (E : Set (Matrix N N ℂ × Matrix M M ℂ)) :=
    E.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  let p : E →⋆ₙₐ[ℂ] Matrix N N ℂ :=
    { toFun := fun a => a.val.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  let q : E →⋆ₙₐ[ℂ] Matrix M M ℂ :=
    { toFun := fun a => a.val.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have hp : Function.Injective p := by
    rintro ⟨⟨x,y⟩,hxy⟩ ⟨⟨x',y'⟩,hxy'⟩ (he : x = x')
    subst x'
    exact Subtype.ext (Prod.ext rfl (Matches.unique_right hxy hxy' hc hd))
  have hq : Function.Injective q := by
    rintro ⟨⟨x,y⟩,hxy⟩ ⟨⟨x',y'⟩,hxy'⟩ (he : y = y')
    subst y'
    exact Subtype.ext (Prod.ext (Matches.unique_left hxy hxy' hc hd) rfl)
  let a : E := ⟨(X,Y),h⟩
  exact (NonUnitalStarAlgHom.norm_map p hp a).trans
    (NonUnitalStarAlgHom.norm_map q hq a).symm

end Trace
end Hubbard.CARTrace

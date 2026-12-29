module

public import Hubbard.CubicOrderedSupport

/-!
# Gevrey estimates for words of coordinate derivatives

In the product argument the induction allows two arbitrary prefixes.
This keeps the estimate uniform in the order of all letters, without
commuting any pair of mixed derivatives.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f g : (ι → ℝ) → ℝ} {A B R S : ℝ}

structure JetBound (f : (ι → ℝ) → ℝ) (A R : ℝ) : Prop where
  amp : 0 ≤ A
  rate : 0 ≤ R
  smooth : ContDiff ℝ ∞ f
  bound : ∀ w x, |jet w f x| ≤ A * R^w.length * (w.length.factorial : ℝ)^2

namespace JetBound

theorem mono (hf : JetBound f A R) (ha : A ≤ B) (hr : R ≤ S) : JetBound f B S := by
  refine ⟨hf.amp.trans ha,hf.rate.trans hr,hf.smooth,fun w x => (hf.bound w x).trans ?_⟩
  have hamp := hf.amp.trans ha
  have hrate := hf.rate
  gcongr

theorem one (ι : Type) [Fintype ι] [DecidableEq ι] (hr : 0 ≤ R) :
    JetBound (1 : (ι → ℝ) → ℝ) 1 R := by
  refine ⟨zero_le_one,hr,contDiff_const,fun w x => ?_⟩
  by_cases hw : w = []
  · simp [hw]
  rw [show jet w (1 : (ι → ℝ) → ℝ) = 0 from jet_const w 1 hw]
  simp only [Pi.zero_apply,abs_zero]
  positivity

theorem sub (hf : JetBound f A R) (hg : JetBound g B R) :
    JetBound (f-g) (A+B) R := by
  refine ⟨add_nonneg hf.amp hg.amp,hf.rate,hf.smooth.sub hg.smooth,fun w x => ?_⟩
  rw [show f-g = f+(-1:ℝ) • g by simp [sub_eq_add_neg],
    jet_add (g := (-1:ℝ) • g) hf.smooth (contDiff_const.smul hg.smooth), jet_smul hg.smooth, Pi.add_apply]
  refine (abs_add_le _ _).trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg]
  exact (add_le_add (hf.bound w x) (hg.bound w x)).trans_eq (by ring)

theorem mul_aux (hf : JetBound f A R) (hg : JetBound g B R)
    (w v z : List ι) (x : ι → ℝ) :
    |jet w (jet v f * jet z g) x| ≤
      2^w.length * (A*B) * R^(v.length+z.length+w.length) *
        ((v.length+z.length+w.length).factorial : ℝ)^2 := by
  have hA := hf.amp
  have hB := hg.amp
  have hR := hf.rate
  induction w generalizing v z with
  | nil =>
    simp only [jet_nil,Pi.mul_apply,abs_mul,List.length_nil,pow_zero,one_mul,Nat.add_zero]
    refine (mul_le_mul (hf.bound v x) (hg.bound z x) (abs_nonneg _) (by positivity)).trans ?_
    have hfac : (v.length.factorial : ℝ) * (z.length.factorial : ℝ) ≤
        ((v.length+z.length).factorial : ℝ) := by
      simpa using Hubbard.Gevrey.factorial_split (v.length+z.length) v.length (by omega)
    calc
      _ = A*B * R^(v.length+z.length) *
          ((v.length.factorial:ℝ) * (z.length.factorial:ℝ))^2 := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  | cons i w ih =>
    have hv := jet_smooth hf.smooth v
    have hz := jet_smooth hg.smooth z
    rw [jet_cons,partialAt_mul hv hz,
      jet_add (f := partialAt i (jet v f) * jet z g) (g := jet v f * partialAt i (jet z g))
        ((partialAt_smooth hv i).mul hz) (hv.mul (partialAt_smooth hz i)),
      Pi.add_apply, ← show jet (v ++ [i]) f = partialAt i (jet v f) by rw [jet_append]; rfl,
      ← show jet (z ++ [i]) g = partialAt i (jet z g) by rw [jet_append]; rfl]
    refine (abs_add_le _ _).trans ((add_le_add (ih (v++[i]) z) (ih v (z++[i]))).trans_eq ?_)
    simp only [List.length_append,List.length_cons,List.length_nil, Nat.zero_add,
      show v.length + 1 + z.length + w.length = v.length + z.length + (w.length+1) by omega,
      show v.length + (z.length + 1) + w.length = v.length + z.length + (w.length+1) by omega]
    rw [pow_succ (2:ℝ)]
    ring

theorem mul (hf : JetBound f A R) (hg : JetBound g B R) :
    JetBound (f*g) (A*B) (2*R) := by
  refine ⟨mul_nonneg hf.amp hg.amp,mul_nonneg (by norm_num) hf.rate,
    hf.smooth.mul hg.smooth, fun w x => ?_⟩
  refine (hf.mul_aux hg w [] [] x).trans_eq ?_
  simp only [List.length_nil,Nat.zero_add,mul_pow]
  ring

theorem mul3 {h : (ι → ℝ) → ℝ} (hf : JetBound f A R) (hg : JetBound g A R)
    (hh : JetBound h A R) : JetBound (f*g*h) (A^3) (4*R) := by
  have hs : R ≤ 2*R := by linarith [hf.rate]
  simpa only [show A*A*A = A^3 by ring,show (2:ℝ)*(2*R) = 4*R by ring]
    using (hf.mul hg).mul (hh.mono le_rfl hs)

theorem partialAt_bound (hf : JetBound f A R) (i : ι) :
    JetBound (partialAt i f) (A*R) (4*R) := by
  have ha := hf.amp
  have hr := hf.rate
  refine ⟨mul_nonneg ha hr,by positivity,partialAt_smooth hf.smooth i,fun w x => ?_⟩
  refine (hf.bound (i::w) x).trans ?_
  have hpow : (w.length:ℝ)+1 ≤ 2^w.length := by
    exact_mod_cast (show w.length+1 ≤ 2^w.length from Nat.lt_two_pow_self)
  simp only [List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ A * R^(w.length+1) * (2^w.length * (w.length.factorial:ℝ))^2 := by gcongr
    _ = _ := by
      rw [pow_succ,mul_pow,mul_pow, ← pow_mul, mul_comm w.length 2, pow_mul]
      norm_num <;> ring

end JetBound
end Hubbard.Line.Cubic

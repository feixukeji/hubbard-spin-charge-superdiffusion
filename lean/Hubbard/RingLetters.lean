module

public import Hubbard.RingHead
public import Hubbard.RingExpansionFront
public import Hubbard.RingTileShift
public import Hubbard.RingTileNorm
public import Hubbard.RingGaussianSpin

/-! # Local matrices underlying the word expansion -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open AuxConvolution AuxTile AuxRebuild Line Line.RingMarked Fock CARTrace Finset

variable (p : Model) {n k w d : ℕ} [NeZero n]

def bound : ℝ := max 2 (RingTileNorm.uniform p.U p.μ).choose

theorem two_le_bound : 2 ≤ bound p := le_max_left _ _

def localEntry (n : ℕ) [NeZero n] (m : Bool) (w d : ℕ) (i j : Fin 2) :=
  ringShift (n : Fin (2*n)) (headMatrix annihilator p.U p.μ m 0 0 w d i j)

theorem entry_shift (m : Bool) (x a : Fin (2*n)) (w d : ℕ) (i j : Fin 2) :
    ringShift (x + (a - (n:Fin (2*n)))) (localEntry p n m w d i j) =
      headMatrix annihilator p.U p.μ m (a+x) 0 w d i j := by
  rw [localEntry,← ringShift_add,add_assoc,sub_add_cancel,add_comm x]
  cases m <;> simp only [headMatrix,ite_true,Bool.false_eq_true,ite_false,tile,
    correctedIns,read_zero_eq,ringShift_residual,ringShift_W']

private theorem aux_match (x : Fin (2*n)) (i j : Fin 2) :
    let P := AuxSplit.aux (AuxPhysical.S annihilator x) i j
    RingReflection.Match x P P := by
  have h (a : Fin 3) := RingReflection.match_S x x a
  simp only [RingReflection.reflect_center] at h
  fin_cases i <;> fin_cases j
  · exact (((h 2).smul Complex.I).neg).smul _
  · exact ((((h 0).smul Complex.I).neg).sub (h 1)).smul _
  · exact ((((h 0).smul Complex.I).neg).add (h 1)).smul _
  · exact ((h 2).smul Complex.I).smul _

theorem entry_match (w : ℕ) (i j : Fin 2) :
    RingReflection.Match (n : Fin (2*n)) (localEntry p n false w 1 i j)
      (localEntry p n false w 1 i j) := by
  let a := (n : Fin (2*n))
  simp only [localEntry,headMatrix,Bool.false_eq_true,ite_false,tile,read_zero_eq,ringShift_W']
  rcases w with _|_|w
  · rw [W'_empty _ _ _ le_rfl,Matrix.zero_apply]
    exact Matches.zero
  · have hw := W'_single_one (read annihilator a) p.U (range (2*n)) (0 : Fin (2*n))
    rw [Fin.val_zero] at hw
    rw [hw]
    have hs : AuxPhysical.S (read annihilator a) 0 = AuxPhysical.S annihilator a := by
      simp only [AuxPhysical.S,AuxPhysical.bilinear,Yangian.E,read,zero_add]
    rw [hs]
    exact aux_match a i j
  · rw [W'_short _ _ (read_car (car_chain _) _) (by omega),Matrix.zero_apply]
    exact Matches.zero

theorem entry_letter (hh : p.h = 0) (hn : 6 ≤ n) {m : Bool}
    (hd : d ∈ headOrders m k) (hw : w ∈ range 7) (i j : Fin 2) :
    Letter p (bound p) m d (localEntry p n m w d i j) := by
  have hw' := mem_range.mp hw
  obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
  obtain ⟨hd₀,_,_⟩ := mem_orders.mp hd₁
  obtain ⟨ht,hr⟩ := (RingTileNorm.uniform p.U p.μ).choose_spec.2 (2*n) 0 w
    (Nat.zero_le _) (by omega) (by omega) d i j
  refine ⟨?_,?_,hd₀,hd₂,?_,?_⟩
  · cases m
    · exact ringShift_tile_zero_mem p.U hn (Nat.zero_le _) (by omega) d i j
    · exact ringShift_residual_zero_mem p.U p.μ hn (Nat.zero_le _) (by omega) d i j
  · rw [localEntry,StarAlgEquiv.norm_map]
    refine le_trans ?_ (le_max_right _ _)
    cases m <;> simp only [headMatrix,ite_true,Bool.false_eq_true,ite_false,tile,
      correctedIns,read_zero_eq]
    · exact ht
    · exact hr
  · rw [localEntry,ringShift_expect]
    rintro (h|⟨rfl,rfl⟩)
    · have hm : m = false := Bool.eq_false_iff.mpr fun he => by have := hd₂ he; omega
      subst m d
      rw [headMatrix,ite_eq_right (by decide),tile,read_zero_eq]
      exact RingTileNorm.W'_one_expect p hh p.U _ _ _ i j
    exact residual_read_expect_zero_all 0 p hh 0 w i j
  · intro hd
    have hm : m = false := Bool.eq_false_iff.mpr fun he => by have := hd₂ he; omega
    subst m d
    exact ⟨_,entry_match p w i j⟩

theorem spin_letter (hh : p.h = 0) :
    Letter p (bound p) false 1 (Gaussian.spinAt n 0) := by
  refine ⟨Gaussian.spinAt_mem ?_ (zero_mem_box 6),(Gaussian.spinAt_norm _ _).trans
    (two_le_bound p),by decide,by simp,fun _ => Gaussian.spin_zero p hh _,fun _ => ?_⟩
  · exact RingWindow.mem_offsets.mpr (by have := NeZero.pos n; omega)
  · have h := RingReflection.match_S (RingWindow.place n 0) (RingWindow.place n 0) 2
    rw [RingReflection.reflect_center] at h
    exact ⟨_,h⟩

theorem spin_expansion (hh : p.h = 0) :
    Expansion p (bound p) false 1 1 (fun _ : Unit =>
      scale n 1 • Gaussian.totalSpin (2*n)) := by
  have h := (Expansion.one (n := n) (ι := Unit × Fin (2*n)) (p := p) (B := bound p)).front
    (spin_letter p hh) (fun _ => 0) (fun _ _ => 1) (by simp)
  refine h.congr fun b => ?_
  simp only [one_smul,mul_one,add_zero]
  rw [← Gaussian.spin_sum]
  exact congrArg (scale n 1 • ·)
    (RingWindow.translates_sum (fun x _ => Gaussian.spinAt_translate n x)).symm

end Hubbard.RingSeries

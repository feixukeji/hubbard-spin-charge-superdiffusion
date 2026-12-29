module

public import Hubbard.YangianEdgeLimit
public import Hubbard.YangianGenerators
public import Hubbard.LineTransverse

/-!
# Finite rows of the current–Yangian overlap

Index zero denotes the current-current contribution and positive indices
give the actual separation of the ordered spin pair. Every term is set
to zero exactly when it would use a site outside the physical chain.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock Yangian Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) {L : ℕ} {x y : ℤ}

def boxProbe (i : ℕ) (x : ℤ) : Family :=
  match i with
  | 0 => currentAt .spin x
  | i+1 => CAt x (x+(i+1:ℕ))

def lineProbe (i : ℕ) (x : ℤ) : ChainAlg :=
  match i with
  | 0 => currentOp .spin x
  | i+1 => COp x (x+(i+1:ℕ))

def probeWidth (i : ℕ) : ℕ := max i 1

def probeFits (L i : ℕ) (x : ℤ) := x ∈ openSites L ∧ x + probeWidth i ∈ openSites L

instance (L i : ℕ) (x : ℤ) : Decidable (probeFits L i x) := by unfold probeFits; infer_instance

def openProbe (L i : ℕ) (x : ℤ) : Mat L :=
  if probeFits L i x then boxProbe i x L else 0

def probeTerm (L i : ℕ) (x z : ℤ) : ℂ :=
  expect p L (openSites L) (openProbe L 0 x * openProbe L i (x+z))

def probeAverage (L i : ℕ) (z : ℤ) : ℂ :=
  (∑ a : Fin L, probeTerm p L i (openPos a) z) / (L:ℂ)

def probeLimit (i : ℕ) (z : ℤ) := pairAt p (currentOp .spin 0) (lineProbe i 0) z

@[simp] theorem width_zero : probeWidth 0 = 1 := rfl

@[simp] theorem width_succ (i : ℕ) : probeWidth (i+1) = i+1 :=
  max_eq_left (by omega)

lemma openSite_index (hx : x ∈ openSites L) : ∃ a : Fin L, x = openPos a := by
  rw [openSites, Finset.mem_Icc] at hx
  exact ⟨⟨(x-1).toNat,by omega⟩, by simp only [openPos]; omega⟩

lemma openMatch_S (i : Fin L) (s : Spin) :
    OpenMatches (S annihilator i s) (SAt (openPos i) s L) :=
  (CARTrace.Matches.gen (Set.mem_univ i) s).star.mul
    (CARTrace.Matches.gen (Set.mem_univ i) (opp s))

lemma openMatch_C (i j : Fin L) :
    OpenMatches (C3 annihilator i j) (CAt (openPos i) (openPos j) L) :=
  (((openMatch_S i up).mul (openMatch_S j down)).sub
    ((openMatch_S i down).mul (openMatch_S j up))).smul _

lemma openMatch_J {i j : Fin L} (h : i.val+1 = j.val) :
    OpenMatches (spinCurrent annihilator i j) (currentAt .spin (openPos i) L) := by
  have hh : openPos i + 1 = openPos j := by unfold openPos; omega
  rw [currentAt, hh]
  have f (s : Spin) := ((openMatch_hop i j s).sub (openMatch_hop j i s)).smul (-Complex.I/2)
  exact (f up).sub (f down)

lemma open_current_zero (h : probeFits L 0 x) :
    expect p L (openSites L) (currentAt .spin x L) = 0 := by
  rw [probeFits, width_zero] at h
  obtain ⟨i,rfl⟩ := openSite_index h.1
  obtain ⟨j,hj⟩ := openSite_index h.2
  have hij : i.val+1 = j.val := by unfold openPos at hj; omega
  rw [← openMatch_expect p (openMatch_J hij), openExpect]
  change Thermal.gibbs _ _ (current annihilator .spin i j) = _
  rw [← bond_as_derivative p .spin hij, gibbs_commutator]

lemma open_S_zero (h : x ∈ openSites L) (s : Spin) :
    expect p L (openSites L) (SAt x s L) = 0 := by
  obtain ⟨i,rfl⟩ := openSite_index h
  rw [← openMatch_expect p (openMatch_S i s)]
  exact finite_transverse p i i s

lemma SAt_mem {T : Set ℤ} (h : x ∈ box L) (ht : x ∈ T) (s : Spin) :
    SAt x s L ∈ supp L T :=
  mul_mem (star_mem (gen_mem (by rw [pos_site h]; exact ht) s))
    (gen_mem (by rw [pos_site h]; exact ht) (opp s))

lemma CAt_mem {T : Set ℤ} (hx : x ∈ box L) (hy : y ∈ box L) (ha : x ∈ T) (hb : y ∈ T) :
    CAt x y L ∈ supp L T :=
  (supp L T).smul_mem (sub_mem (mul_mem (SAt_mem hx ha up) (SAt_mem hy hb down))
    (mul_mem (SAt_mem hx ha down) (SAt_mem hy hb up))) _

lemma SAt_localAt (h : x ∈ box L) (s : Spin) : LocalAt L (SAt x s) :=
  (localAt_destroy h s).adjoint.mul (localAt_destroy h (opp s))

lemma CAt_localAt (hx : x ∈ box L) (hy : y ∈ box L) : LocalAt L (CAt x y) :=
  (((SAt_localAt hx up).mul (SAt_localAt hy down)).sub
    ((SAt_localAt hx down).mul (SAt_localAt hy up))).smul _

lemma norm_SAt (L : ℕ) (x : ℤ) (s : Spin) : ‖SAt x s L‖ ≤ 1 := by
  rw [SAt, S, E]
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact (mul_le_mul (norm_annihilator _ _) (norm_annihilator _ _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma norm_CAt (L : ℕ) (x y : ℤ) : ‖CAt x y L‖ ≤ 1 := by
  have hn (s t : Spin) := norm_mul_le_of_le (norm_SAt L x s) (norm_SAt L y t)
  rw [CAt,C3,cross,norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hn up down) (hn down up))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by norm_num)

lemma norm_boxProbe (i L : ℕ) (x : ℤ) : ‖boxProbe i x L‖ ≤ 2 := by
  cases i with
  | zero => exact norm_currentAt .spin x L
  | succ i => exact (norm_CAt _ _ _).trans (by norm_num)

lemma boxProbe_localAt (i : ℕ) (hx : x ∈ box L) (hy : x+probeWidth i ∈ box L) :
    LocalAt L (boxProbe i x) := by
  cases i with
  | zero => rw [width_zero] at hy; exact currentAt_localAt .spin x hx hy
  | succ i => rw [width_succ] at hy; exact CAt_localAt hx hy

lemma boxProbe_local (i : ℕ) (x : ℤ) : Local (boxProbe i x) := by
  cases i
  · exact currentAt_local _ _
  · exact CAt_local _ _

lemma boxProbe_mem {T : Set ℤ} (i : ℕ) (hx : x ∈ box L) (hy : x+probeWidth i ∈ box L)
    (ha : x ∈ T) (hb : x+probeWidth i ∈ T) : boxProbe i x L ∈ supp L T := by
  cases i with
  | zero => rw [width_zero] at hy hb; exact currentAt_mem .spin x hx hy ha hb
  | succ i => rw [width_succ] at hy hb; exact CAt_mem hx hy ha hb

lemma boxProbe_limit (i : ℕ) (x : ℤ) :
    ofQuasi (boxProbe_local i x).quasi = lineProbe i x := by cases i <;> rfl

lemma translate_lineProbe (i : ℕ) (x z : ℤ) :
    translate z (lineProbe i x) = lineProbe i (x+z) := by
  cases i with
  | zero => exact translate_currentOp _ _ _
  | succ i =>
    simp only [lineProbe, COp_eq, C3, cross, map_smul, map_sub, map_mul, translate_S]
    rw [show x+(i+1:ℕ)+z = x+z+(i+1:ℕ) by omega]

lemma probeLimit_eq (i : ℕ) (x z : ℤ) :
    probeLimit p i z = state p (currentOp .spin x * lineProbe i (x+z)) := by
  rw [probeLimit, pairAt, star_currentOp, chainCov, state_currentOp, zero_mul, sub_zero,
    ← state_translate p x, map_mul, translate_currentOp, ← translate_add_apply,
    translate_lineProbe, zero_add, zero_add, add_comm z x]

end Hubbard.Line

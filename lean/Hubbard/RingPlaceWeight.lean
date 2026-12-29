module

public import Hubbard.RingPlaceBijection
public import Hubbard.RingBlockMass

/-!
# Translation of the degree-two blocks to their anchors

The single displacement variable of a singleton is constrained to zero.
All other displacements are summed with their signs. Only the commuting
scalar expectations are regrouped.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMixed RingMarked
variable {k n P : ℕ} [NeZero n] (p : Model) (g : Fin k → Fin P)
  (A : Fin k → Chain.Space (2*n)) (mark : Fin P → Bool)

def block (f : Fin k → Fin (2*n)) (b : Fin P) :=
  observe p (mark b) (Cumulant.word (placed A f) (group g b))

def kernel (b : Fin P) (u : Fin (2*n)) : ℂ :=
  if (group g b).card = 1 ∧ u ≠ 0 then 0
  else block p g A mark (positions g (fun _ => u) 0) b

theorem block_shift (r x : Fin P → Fin (2*n)) (b : Fin P) :
    block p g A mark (positions g r x) b =
      block p g A mark (positions g (fun _ => r b) 0) b := by
  unfold block
  rw [← observe_shift p (mark b) (x b)
    (Cumulant.word (placed A (positions g (fun _ => r b) 0)) (group g b))]
  congr 1
  simp only [Cumulant.word,map_list_prod,List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have he := mem_group.mp ((mem_sort _).mp hi)
  simp only [placed,Function.comp_apply,← ringShift_add,positions,off,he,Pi.zero_apply,zero_add]

open Classical in
theorem kernel_prod (r x : Fin P → Fin (2*n)) :
    ∏ b, kernel p g A mark b (r b) =
      if valid g r then ∏ b, block p g A mark (positions g r x) b else 0 := by
  classical
  by_cases h : valid g r
  · rw [ite_eq_left h]
    refine prod_congr rfl fun b _ => ?_
    rw [kernel,ite_eq_right (fun hh => hh.2 (h b hh.1)),block_shift p g A mark r x]
  · rw [ite_eq_right h]
    unfold valid at h
    push Not at h
    obtain ⟨b,hb,hr⟩ := h
    exact prod_eq_zero (mem_univ b) (by rw [kernel,ite_eq_left ⟨hb,hr⟩])

variable {g} {q : Fin k → ℕ}

theorem block_positions (row width : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hg : ∀ b, ∑ i ∈ group g b, q i = 2) :
    ∑ f, mask row width f * ∏ b, block p g A mark f b =
      placements row width g (kernel p g A mark) := by
  classical
  rw [positions_sum hq hg,placements]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  by_cases h : valid g r
  · rw [ite_eq_left h]
    refine sum_congr rfl fun x _ => ?_
    rw [kernel_prod p g A mark r x,ite_eq_left h,mul_comm]
  · rw [ite_eq_right h]
    symm
    exact sum_eq_zero fun x _ => by rw [kernel_prod p g A mark r x,ite_eq_right h,zero_mul]

theorem singleton_kernel {i : Fin k} {b : Fin P} (hb : group g b = {i})
    (u : Fin (2*n)) :
    kernel p g A mark b u = if u = 0 then observe p (mark b) (A i) else 0 := by
  rw [kernel,block,hb,card_singleton,Cumulant.word_singleton,placed,singleton_pos hb,
    Pi.zero_apply,ringShift_zero]
  by_cases h : u = 0 <;> simp [h]

theorem pair_kernel {i j : Fin k} {b : Fin P} (hij : i < j) (hb : group g b = {i,j})
    (u : Fin (2*n)) :
    kernel p g A mark b u = observe p (mark b) (A i * ringShift u (A j)) := by
  obtain ⟨ha,ha'⟩ := pair_pos hij hb (fun _ => u) 0
  have hs : ({i,j} : Finset (Fin k)).sort (· ≤ ·) = [i,j] := by
    rw [sort_insert (· ≤ ·) (by simpa using hij.le) (by simp [hij.ne])]
    simp
  simp only [kernel,hb,card_insert_of_notMem (show i ∉ ({j} : Finset (Fin k)) by simp [hij.ne]),
    card_singleton,show (1:ℕ)+1 ≠ 1 by decide, false_and,ite_false,block,Cumulant.word,hs,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,placed,ha,ha',Pi.zero_apply,
    zero_add,ringShift_zero]

variable {A} {B : ℝ} {t : Fin k → Bool}

theorem kernel_cost (hn : 6 ≤ n) (hB : 2 ≤ B)
    (ha : ∀ i, Letter p B (t i) (q i) (A i))
    (hg : ∀ b, ∑ i ∈ group g b, q i = 2) (b : Fin P) :
    massCost (kernel p g A mark) b ≤ 7 * blockCost p B := by
  have hq (i) : 0 < q i := (ha i).2.2.1
  have hc := blockCost_pos p hB
  rcases alternatives hq hg b with ⟨i,hi,hqi⟩|⟨i,j,hij,hb,hqi,hqj⟩
  · have hx := ha i
    rw [hqi] at hx
    rw [massCost,sum_eq_single 0]
    · rw [singleton_kernel p A mark hi,ite_eq_left rfl,margin,coord_zero]
      norm_num
      linarith [single_mass p hn hB (mark b) hx]
    · intro u _ hu
      rw [singleton_kernel p A mark hi,ite_eq_right hu,norm_zero,mul_zero]
    · simp
  · have hx := ha i
    have hy := ha j
    rw [hqi] at hx
    rw [hqj] at hy
    refine le_trans ?_ ((pair_mass p hn hB (mark b) hx hy).trans (by linarith))
    refine sum_le_sum fun u _ => ?_
    rw [pair_kernel p A mark hij hb,margin,Nat.cast_add,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem block_error (hn : 6 ≤ n) (hB : 2 ≤ B) (hp : 1 ≤ P)
    (ha : ∀ i, Letter p B (t i) (q i) (A i))
    (hg : ∀ b, ∑ i ∈ group g b, q i = 2) (row width : Fin k → ℕ)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖(∑ f, mask row width f * ∏ b, block p g A mark f b) -
      (∏ b, mass row g (kernel p g A mark) b) *
        (((2*n:ℕ):ℂ)^P / P.factorial * orders row g)‖ ≤
      2 * (P:ℝ) * (P+2) * ((2*n:ℕ):ℝ)^(P-1) * (7 * blockCost p B)^P := by
  have hq (i) : 0 < q i := (ha i).2.2.1
  rw [block_positions p A mark row width hq hg]
  refine (placements_error row width g _ hp hq hg h₁ hw).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he := prod_le_prod₀ (s := univ) (fun b _ => (norm_nonneg _).trans
    (mass_le row g (kernel p g A mark) b)) (fun b _ => kernel_cost p mark hn hB ha hg b)
  simpa only [prod_const,card_univ,Fintype.card_fin] using he

end Hubbard.Line.RingPlace

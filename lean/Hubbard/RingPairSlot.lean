module

public import Hubbard.RingSlot
public import Hubbard.TraceReplica

/-! # Physical transfer between two distinct slots -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked Finset Fock

variable (p : Model) {K n : ℕ} [NeZero n]

theorem counter_well (r : ℕ) (z : Bool) (x y : Level K) (s : Shape)
    (hs : s ∈ counter K z r x y) : WellFormed s := by
  rw [counter] at hs
  split at hs
  · cases z
    · exact (path_info r _ x.2 y.2 hs).1
    simp only [choices,ite_true] at hs
    split at hs
    · rw [Multiset.mem_singleton] at hs
      subst s
      intro v hv
      have h := (List.mem_replicate.mp hv).2
      subst v
      simp [Piece.Valid,spinPiece]
    · simp at hs
  · simp at hs

theorem empty_counter (r : ℕ) (z : Bool) (x y : Level K) :
    [] ∈ counter K z r x y ↔ x = y := by
  constructor
  · intro h
    have he := (counter_degree h).1
    simp only [size,List.map_nil,List.sum_nil,add_zero] at he
    rw [counter_zero r z x y (Fin.ext he)] at h
    split at h
    · assumption
    · simp at h
  rintro rfl
  simp [counter_zero r z x x rfl]

def enabled (z : Bool) (x y : Level K) : Prop :=
  x.1.val+1 = y.1.val ∧ ¬ (z ∧ x.2 ≠ y.2)

instance (z : Bool) (x y : Level K) : Decidable (enabled z x y) := by
  unfold enabled
  infer_instance

def linearPart (K : ℕ) (z : Bool) (r : ℕ) (x y : Level K) :=
  (counter K z r x y).filter (fun s => size s = 1)

def leaf (r : ℕ) (a : RingCrossGenerator.α) : Piece := ⟨r,1,1,a⟩

theorem linearPart_eq (z : Bool) (r : ℕ) (x y : Level K) :
    linearPart K z r x y = if enabled z x y then {[leaf r (diagSlot z x.2 y.2)]} else 0 := by
  by_cases h : x.1.val + 1 = y.1.val
  · rw [linearPart,counter_one _ _ _ _ h]
    by_cases ha : z ∧ x.2 ≠ y.2 <;> simp [leaf,enabled,h,ha,size]
  rw [ite_eq_right (fun he => h he.1)]
  apply Multiset.eq_zero_of_forall_notMem
  intro s hs
  obtain ⟨hs,he⟩ := Multiset.mem_filter.mp hs
  have hh := (counter_degree hs).1
  change size s = 1 at he
  rw [he] at hh
  exact h hh

theorem leaf_value (r : ℕ) (a : RingCrossGenerator.α) (x : Fin (2*n)) :
    ringShift (-(n:Fin (2*n))+x) ((leaf r a).value p n) = RingCrossGenerator.X p n a x := by
  rcases a with _|⟨i,j⟩
  · change ringShift _ (density annihilator .spin (RingWindow.place n 0)) =
      density annihilator .spin x
    rw [ringShift_density]
    simp [RingWindow.place]
  · have he := value_shift p (-(n:Fin (2*n))+x) r 1 1 i j
    rw [← add_assoc,add_neg_cancel,zero_add] at he
    exact he

theorem pair_step {r r' : ℕ} (hr : r ≠ r') (a a' : RingCrossGenerator.α) (b : Bool) :
    localStep p n b [leaf r a,leaf r' a'] =
      (susceptibility p .spin : ℂ)⁻¹ * ∑ x,
        observe p b (RingCrossGenerator.X p n a 0 * RingCrossGenerator.X p n a' x) := by
  rw [localStep,blockEntry,ite_eq_left (by rfl),localWeight,twoPoint]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have hh : (leaf r a).row = (leaf r' a').row → 0 < RingMixed.coord x :=
    fun he => (hr he).elim
  rw [ite_eq_left hh,← observe_shift p b (-(n:Fin (2*n))),
    map_mul,← ringShift_add,leaf_value]
  have h := leaf_value p r a (0 : Fin (2*n))
  rw [add_zero] at h
  rw [h]

def replicaNoise (K : ℕ) (z b : Bool) : Fin 3 → Matrix (Level K) (Level K) ℂ :=
  if b then 0 else noise K z

theorem noise_pair (z z' b : Bool) (x y x' y' : Level K) :
    (∑ a, replicaNoise K z b a x y * replicaNoise K z' b a x' y') =
      if enabled z x y ∧ enabled z' x' y' then
        (if b then 0 else ∑ u ∈ Insertion.axes,
          RingCrossGenerator.c (diagSlot z x.2 y.2) u * RingCrossGenerator.c (diagSlot z' x'.2 y'.2) u)
      else 0 := by
  cases b
  · by_cases h : enabled z x y
    · by_cases h' : enabled z' x' y'
      · rw [ite_eq_left ⟨h,h'⟩]
        simp [replicaNoise,noise,h.1,h'.1,vectorEntry,h.2,h'.2,Insertion.sum_axes,
          Fin.sum_univ_three]
      rw [ite_eq_right (fun hh => h' hh.2)]
      unfold enabled at h'
      by_cases he : x'.1.val + 1 = y'.1.val
      · have ht := not_not.mp (fun h₀ => h' ⟨he,h₀⟩)
        simp [replicaNoise,noise,he,vectorEntry,ht]
      simp [replicaNoise,noise,he]
    rw [ite_eq_right (fun hh => h hh.1)]
    unfold enabled at h
    by_cases he : x.1.val + 1 = y.1.val
    · have ht := not_not.mp (fun h₀ => h ⟨he,h₀⟩)
      simp [replicaNoise,noise,he,vectorEntry,ht]
    simp [replicaNoise,noise,he]
  · simp [replicaNoise]

theorem transfer_pair_limit (hh : p.h = 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ (K r r' : ℕ), r ≠ r' →
      ∀ (z z' b : Bool) (x y x' y' : Level K),
      ‖((joinShapes (linearPart K z r x y) (linearPart K z' r' x' y')).map (localStep p n b)).sum -
        ∑ a, replicaNoise K z b a x y * replicaNoise K z' b a x' y'‖ ≤ C / ((2*n:ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := RingCrossGenerator.limit p hh
  refine ⟨C,hC,?_⟩
  intro n inst hn K r r' hr z z' b x y x' y'
  rw [linearPart_eq,linearPart_eq,noise_pair]
  by_cases he : enabled z x y
  · by_cases he' : enabled z' x' y'
    · rw [ite_eq_left he,ite_eq_left he',ite_eq_left ⟨he,he'⟩,joinShapes,Multiset.singleton_bind,
        Multiset.map_singleton,Multiset.map_singleton,Multiset.sum_singleton]
      exact (congrArg (fun v => ‖v - _‖) (pair_step p (n := n) hr _ _ b)).le.trans
        (h n hn _ _ b)
    simp [he',joinShapes]
    positivity
  simp [he,joinShapes]
  positivity

end Hubbard.RingSeries

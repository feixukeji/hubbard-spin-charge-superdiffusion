module

public import Hubbard.TraceContinuousGrid

/-!
# Left dyadic approximation and continuity

On a path with eventual dyadic edge bounds on each bounded interval, two
successive approximations differ by at most one finer edge. Their geometric
tail bound is uniform in time. Nearby times have equal or adjacent left
endpoints, which also controls the oscillation of the limit.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal
namespace Hubbard.TraceBrownian.Dyadic

def index (m : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ) * 2^m⌋₊

def left (m : ℕ) (t : ℝ≥0) : ℝ≥0 := node m (index m t)

private theorem index_le (m : ℕ) (t : ℝ≥0) : (index m t : ℝ) ≤ t * (2:ℝ)^m :=
  Nat.floor_le (by positivity)

private theorem lt_index_add (m : ℕ) (t : ℝ≥0) :
    (t:ℝ) * 2^m < (index m t : ℝ) + 1 := Nat.lt_floor_add_one _

theorem dist_left (m : ℕ) (t : ℝ≥0) : dist (left m t) t < 1 / (2:ℝ)^m := by
  rw [NNReal.dist_eq, abs_sub_comm]
  unfold left node
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (index_le m t))),
    sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity), add_comm (1:ℝ)]
  exact lt_index_add m t

theorem tendsto_left (t : ℝ≥0) : Tendsto (fun m => left m t) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => (dist_left m t).le) ?_
  simp only [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem index_lt {t : ℝ≥0} {K : ℕ} (m : ℕ) (ht : t < K) :
    index m t < K * 2^m := by
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) (by positivity)

private theorem index_succ (m : ℕ) (t : ℝ≥0) :
    index (m+1) t = 2 * index m t ∨ index (m+1) t = 2 * index m t + 1 := by
  have hl : 2 * index m t ≤ index (m+1) t := by
    apply (Nat.le_floor ?_)
    push_cast
    rw [pow_succ]
    linarith [index_le m t]
  have hu : index (m+1) t < 2 * index m t + 2 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    rw [pow_succ]
    linarith [lt_index_add m t]
  omega

private theorem index_near {s t : ℝ≥0} {m : ℕ} (h : dist s t < 1 / (2:ℝ)^m) :
    index m s < index m t + 2 := by
  rw [NNReal.dist_eq] at h
  have h' := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp (abs_lt.mp h).2
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  linarith [lt_index_add m t]

private theorem node_double (m k : ℕ) : node m k = node (m+1) (2*k) := by
  apply NNReal.eq
  unfold node
  push_cast
  rw [pow_succ]
  field_simp

def Edges (f : SamplePath) (K m : ℕ) : Prop :=
  ∀ k : ℕ, k < K * 2^m → dist (f (node m k)) (f (node m (k+1))) ≤ ratio ^ m

def Regular (f : SamplePath) : Prop := ∀ K : ℕ, ∀ᶠ m in atTop, Edges f K m

variable {f : SamplePath} {K m : ℕ}

private theorem Edges.step (h : Edges f K (m+1)) {t : ℝ≥0} (ht : t < K) :
    dist (f (left m t)) (f (left (m+1) t)) ≤ ratio ^ (m+1) := by
  unfold left
  rw [node_double m]
  rcases index_succ m t with hi | hi
  · rw [hi, dist_self]
    exact pow_nonneg ratio_pos.le _
  · rw [hi]
    apply h
    have := index_lt (m+1) ht
    omega

private theorem Edges.near (h : Edges f K m) {s t : ℝ≥0} (hs : s < K) (ht : t < K)
    (hst : dist s t < 1 / (2:ℝ)^m) :
    dist (f (left m s)) (f (left m t)) ≤ ratio ^ m := by
  have h₁ := index_near hst
  have h₂ := index_near (s := t) (t := s) (m := m) (by rwa [dist_comm])
  unfold left
  rcases show index m s = index m t ∨ index m s = index m t + 1 ∨
      index m t = index m s + 1 by omega with hi | hi | hi
  · rw [hi, dist_self]
    exact pow_nonneg ratio_pos.le _
  · rw [hi, dist_comm]
    exact h _ (index_lt m ht)
  · rw [hi]
    exact h _ (index_lt m hs)

/-- A coordinatewise limit, defined on the entire product measurable space. -/
def pathLimit (f : SamplePath) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun m => f (left m t))

theorem measurable_pathLimit : Measurable pathLimit := by
  apply measurable_pi_iff.mpr
  intro t
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun m (f : SamplePath) => f (left m t))
    (fun _ => (measurable_pi_apply _).stronglyMeasurable)).measurable

private theorem tail_bound (h : ∀ j ≥ m, Edges f K j) {t : ℝ≥0} (ht : t < K) :
    Tendsto (fun j => f (left j t)) atTop (𝓝 (pathLimit f t)) ∧
      dist (pathLimit f t) (f (left m t)) ≤ ratio ^ m / (1 - ratio) := by
  let g := fun j => f (left (j+m) t)
  have hg (j : ℕ) : dist (g j) (g (j+1)) ≤ ratio ^ m * ratio ^ j := by
    unfold g
    rw [show j+1+m = j+m+1 by omega, ← pow_add, add_comm m]
    exact ((h (j+m+1) (by omega)).step ht).trans
      (pow_le_pow_of_le_one ratio_pos.le ratio_lt_one.le (by omega))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ ratio_lt_one hg)
  have hx' : Tendsto (fun j => f (left j t)) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat m).mp hx
  rw [show pathLimit f t = x from hx'.limUnder_eq]
  refine ⟨hx', ?_⟩
  rw [dist_comm]
  simpa only [g, zero_add] using dist_le_of_le_geometric_of_tendsto₀ _ _ ratio_lt_one hg hx

theorem Regular.tendsto (h : Regular f) (t : ℝ≥0) :
    Tendsto (fun m => f (left m t)) atTop (𝓝 (pathLimit f t)) := by
  obtain ⟨K, ht⟩ := exists_nat_gt t
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h K)
  exact (tail_bound hm ht).1

theorem Regular.uniform (h : Regular f) (T : ℝ≥0) :
    TendstoUniformlyOn (fun m t => f (left m t)) (pathLimit f) atTop (Set.Iic T) := by
  obtain ⟨K, hK⟩ := exists_nat_gt T
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h K)
  have hlim : Tendsto (fun j : ℕ => ratio ^ j / (1 - ratio)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt_one).div_const
      (1 - ratio)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop m, hlim.eventually (gt_mem_nhds hε)] with j hj hj'
  intro t ht
  exact lt_of_le_of_lt (tail_bound (m := j) (fun _ hk => hm _ (hj.trans hk))
    (lt_of_le_of_lt ht hK)).2 hj'

theorem Regular.continuous (h : Regular f) : Continuous (pathLimit f) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, ht⟩ := exists_nat_gt t
  have he : 0 < ε / 3 := by positivity
  have hu := Metric.tendstoUniformlyOn_iff.mp (h.uniform K) _ he
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt_one).eventually
    (gt_mem_nhds he)
  obtain ⟨m, hm, hm', hm''⟩ := ((h K).and (hu.and hr)).exists
  filter_upwards [gt_mem_nhds ht, Metric.ball_mem_nhds t (by positivity : 0 < 1 / (2:ℝ)^m)]
    with s hs hst
  have hnear := (hm.near hs ht hst).trans_lt hm''
  refine (dist_triangle4 _ (f (left m s)) (f (left m t)) _).trans_lt ?_
  rw [dist_comm (f (left m t)) (pathLimit f t)]
  linarith [hm' s (le_of_lt hs), hm' t ht.le]

end Hubbard.TraceBrownian.Dyadic

module

public import Hubbard.BoxInclusion
public import Hubbard.RingCorrelation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Realizing the entire completed CAR algebra in physical finite chains

The completion introduces no extra elements beyond quasi-local families.
We choose approximations inside the radius n-1 box at stage n. Consequently
the same representative can be read in both the 2n and the 2n+1 site Fock
spaces. Approximation is in the operator norm, independently of the state.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable {X Y : Family} {A : ChainAlg}

theorem quasi_of_tendsto_boxEmbed
    (h : Tendsto (fun n => boxEmbed n (X n)) atTop (𝓝 A)) : Quasi X := by
  intro ε hε
  obtain ⟨_,⟨Y,hy,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (dense_local A) (ε/2) (by positivity)
  refine ⟨Y,hy,?_⟩
  filter_upwards [hy.boxEmbed_eventually,Metric.tendsto_nhds.mp h (ε/2) (by positivity)]
    with n he hn
  have ht := dist_triangle (boxEmbed n (X n)) A (ofQuasi hy.quasi)
  rw [← he,(boxEmbed_isometry n).dist_eq,dist_eq_norm] at ht
  rw [← he] at hd
  linarith

theorem quasi_iff_cauchy_boxEmbed :
    Quasi X ↔ CauchySeq (fun n => boxEmbed n (X n)) := by
  refine ⟨fun hx => hx.tendsto_boxEmbed.cauchySeq,fun h => ?_⟩
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete h
  exact quasi_of_tendsto_boxEmbed hA

/-- Two physical readings exist on the full tail, including even lengths. -/
def InteriorRead (X : Family) : Prop :=
  ∀ᶠ n in atTop, EvenMatches (evenRead (X n)) (X n)

theorem Local.interiorRead (hx : Local X) : InteriorRead X := hx.evenRead_eventually

theorem exists_box_approximation (A : ChainAlg) (m : ℕ) :
    ∃ U : Mat m, ∀ V : Mat m, dist A (boxEmbed m U) < dist A (boxEmbed m V) + 1/((m:ℝ)+1) := by
  let S := Set.range (boxEmbed m)
  have hs : S.Nonempty := ⟨_,0,rfl⟩
  obtain ⟨_,⟨U,rfl⟩,hu⟩ := (Metric.infDist_lt_iff (x := A) hs).mp
    (lt_add_of_pos_right (Metric.infDist A S) (show 0 < 1/((m:ℝ)+1) by positivity))
  exact ⟨U,fun V => hu.trans_le (add_le_add_left
    (Metric.infDist_le_dist_of_mem (show boxEmbed m V ∈ S from ⟨V,rfl⟩)) _)⟩

def boxApprox (A : ChainAlg) (n : ℕ) : Mat n :=
  (exists_box_approximation A n).choose

theorem boxApprox_limit (A : ChainAlg) :
    Tendsto (fun n => boxEmbed n (boxApprox A n)) atTop (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_,⟨Y,hy,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (dense_local A) (ε/2) (by positivity)
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hy.boxEmbed_eventually,ht.eventually (gt_mem_nhds (half_pos hε))] with n hn h
  have he := (exists_box_approximation A n).choose_spec (Y n)
  rw [hn] at he
  rw [dist_comm]
  exact he.trans ((add_lt_add hd h).trans_eq (add_halves ε))

/-- Leave one spare site at either end before reading a physical length. -/
def realize (A : ChainAlg) : Family :=
  fun n => boxInclusion (Nat.sub_le n 1) (boxApprox A (n-1))

theorem realize_limit (A : ChainAlg) :
    Tendsto (fun n => boxEmbed n (realize A n)) atTop (𝓝 A) := by
  have ht : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop (m+1)).mono fun n hn => by omega
  simpa only [realize,boxEmbed_boxInclusion,Function.comp_def] using (boxApprox_limit A).comp ht

theorem realize_quasi (A : ChainAlg) : Quasi (realize A) :=
  quasi_of_tendsto_boxEmbed (realize_limit A)

@[simp] theorem ofQuasi_realize (A : ChainAlg) : ofQuasi (realize_quasi A) = A :=
  tendsto_nhds_unique (realize_quasi A).tendsto_boxEmbed (realize_limit A)

theorem realize_interior (A : ChainAlg) : InteriorRead (realize A) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply evenRead_matches (r := n-1) _ (by omega)
  exact boxInclusion_mem _ (by rw [supp_box_top]; trivial)

theorem surjective_toChain : Function.Surjective toChain :=
  fun A => ⟨Rep.mk (realize_quasi A),ofQuasi_realize A⟩

theorem exists_physical_representative (A : ChainAlg) :
    ∃ X : Family, ∃ hx : Quasi X, InteriorRead X ∧ ofQuasi hx = A :=
  ⟨realize A,realize_quasi A,realize_interior A,ofQuasi_realize A⟩

theorem InteriorRead.length_norm (hi : InteriorRead X) :
    ∀ᶠ L in atTop, ‖readAtLength X L‖ = ‖X (L/2)‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  let m := L/2
  have hm := hN m (by unfold m; omega)
  rcases (show L = 2*m ∨ L = 2*m+1 by unfold m; omega) with h|h
  · rw [h, readAtLength_even, show 2*m/2 = m by omega]
    exact evenMatches_norm_eq hm
  · rw [h, readAtLength_odd, show (2*m+1)/2 = m by omega]

theorem InteriorRead.length_norm_limit (hi : InteriorRead X) (hx : Quasi X) :
    Tendsto (fun L => ‖readAtLength X L‖) atTop (𝓝 ‖ofQuasi hx‖) := by
  have ht : Tendsto (fun L : ℕ => L/2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop (2*m)).mono fun n hn => by omega
  exact (hx.tendsto_norm_ofQuasi.comp ht).congr' (hi.length_norm.mono fun _ h => h.symm)

def physicalRead (A : ChainAlg) (L : ℕ) := readAtLength (realize A) L

theorem physicalRead_norm_limit (A : ChainAlg) :
    Tendsto (fun L => ‖physicalRead A L‖) atTop (𝓝 ‖A‖) := by
  simpa only [physicalRead,ofQuasi_realize] using
    (realize_interior A).length_norm_limit (realize_quasi A)

end Hubbard.Line

module

public import Hubbard.LineRep

/-!
# The infinite Hubbard chain as a C⋆-algebra

The completion automatically identifies representatives whose difference
tends to zero in operator norm. The algebraic operations and the involution
are induced by the corresponding pointwise operations on finite matrices.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

/-- Separated completion of the quasi-local box families in their limiting
operator seminorm. -/
abbrev ChainAlg := Completion Rep

instance : Star ChainAlg := ⟨Completion.map (star : Rep → Rep)⟩

theorem star_coe_rep (x : Rep) : star (x : ChainAlg) = (↑(star x) : ChainAlg) :=
  Completion.map_coe star_isometry.uniformContinuous x

instance : ContinuousStar ChainAlg where
  continuous_star := Completion.continuous_map

instance : StarRing ChainAlg where
  star_involutive a := by
    induction a using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => rw [star_coe_rep, star_coe_rep, star_star]
  star_mul a b := by
    induction a, b using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => rw [← Completion.coe_mul, star_coe_rep, star_mul, Completion.coe_mul,
        star_coe_rep, star_coe_rep]
  star_add a b := by
    induction a, b using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => rw [← Completion.coe_add, star_coe_rep, star_add, Completion.coe_add,
        star_coe_rep, star_coe_rep]

instance : NormedAlgebra ℂ ChainAlg where
  norm_smul_le z x := norm_smul_le z x

instance : StarModule ℂ ChainAlg where
  star_smul z a := by
    induction a using Completion.induction_on with
    | hp =>
      apply isClosed_eq
      · exact continuous_star.comp (continuous_id.const_smul z)
      · exact continuous_star.const_smul (star z)
    | ih x => rw [← Completion.coe_smul, star_coe_rep, star_smul, Completion.coe_smul,
        star_coe_rep]

instance : CStarAlgebra ChainAlg where
  norm_mul_self_le a := by
    induction a using Completion.induction_on with
    | hp => apply isClosed_le <;> fun_prop
    | ih x =>
      rw [star_coe_rep, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe,
        Rep.norm_star_mul_self]

theorem norm_one_line : ‖(1 : ChainAlg)‖ = 1 := by
  rw [← Completion.coe_one Rep, Completion.norm_coe]
  exact tendsto_nhds_unique (1 : Rep).tendsto_norm (by simp)

instance : Nontrivial ChainAlg := by
  refine ⟨0, 1, fun h => ?_⟩
  have hc := norm_one_line
  rw [← h, norm_zero] at hc
  exact zero_ne_one hc

/-- The canonical unital star algebra morphism to the infinite chain. -/
def toChain : Rep →⋆ₐ[ℂ] ChainAlg where
  toFun := (↑)
  map_one' := Completion.coe_one Rep
  map_zero' := Completion.coe_zero
  map_add' := Completion.coe_add
  map_mul' := Completion.coe_mul
  commutes' _ := rfl
  map_star' x := (star_coe_rep x).symm

variable {X Y : Family}

def ofQuasi (hx : Quasi X) : ChainAlg := toChain (Rep.mk hx)

@[simp] theorem ofQuasi_rep (x : Rep) : ofQuasi x.quasi = (x : ChainAlg) := rfl

@[simp] theorem ofQuasi_zero : ofQuasi Quasi.zero = 0 := map_zero toChain
@[simp] theorem ofQuasi_one : ofQuasi Quasi.one = 1 := map_one toChain

@[simp] theorem ofQuasi_add (hx : Quasi X) (hy : Quasi Y) :
    ofQuasi (hx.add hy) = ofQuasi hx + ofQuasi hy :=
  map_add toChain (Rep.mk hx) (Rep.mk hy)

@[simp] theorem ofQuasi_mul (hx : Quasi X) (hy : Quasi Y) :
    ofQuasi (hx.mul hy) = ofQuasi hx * ofQuasi hy :=
  map_mul toChain (Rep.mk hx) (Rep.mk hy)

@[simp] theorem ofQuasi_sub (hx : Quasi X) (hy : Quasi Y) :
    ofQuasi (hx.sub hy) = ofQuasi hx - ofQuasi hy :=
  map_sub toChain (Rep.mk hx) (Rep.mk hy)

@[simp] theorem ofQuasi_neg (hx : Quasi X) :
    ofQuasi hx.neg = -ofQuasi hx := map_neg toChain (Rep.mk hx)

@[simp] theorem ofQuasi_smul (hx : Quasi X) (z : ℂ) :
    ofQuasi (hx.smul z) = z • ofQuasi hx := map_smul toChain z (Rep.mk hx)

@[simp] theorem ofQuasi_star (hx : Quasi X) :
    ofQuasi hx.adjoint = star (ofQuasi hx) := map_star toChain (Rep.mk hx)

theorem norm_ofQuasi (hx : Quasi X) :
    ‖ofQuasi hx‖ = normLimit X := Completion.norm_coe (Rep.mk hx)

theorem Quasi.tendsto_norm_ofQuasi (hx : Quasi X) :
    Tendsto (fun n => ‖X n‖) atTop (𝓝 ‖ofQuasi hx‖) := by
  rw [norm_ofQuasi]
  exact hx.tendsto_norm

theorem ofQuasi_eq_iff (hx : Quasi X) (hy : Quasi Y) :
    ofQuasi hx = ofQuasi hy ↔ Tendsto (fun n => ‖X n - Y n‖) atTop (𝓝 0) := by
  have ht := (hx.sub hy).tendsto_norm_ofQuasi
  rw [ofQuasi_sub hx hy] at ht
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact ⟨fun he => he ▸ ht, fun hl => tendsto_nhds_unique ht hl⟩

theorem ofQuasi_congr (hx : Quasi X) (hy : Quasi Y) (h : ∀ᶠ n in atTop, X n = Y n) :
    ofQuasi hx = ofQuasi hy := by
  apply (ofQuasi_eq_iff hx hy).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  simp [hn]

/-- For a local family the norm is already exact as soon as its support fits. -/
theorem LocalAt.norm_ofQuasi_eq {r n : ℕ} (hx : LocalAt r X) (hn : r ≤ n) :
    ‖ofQuasi (Local.quasi (X := X) ⟨r, hx⟩)‖ = ‖X n‖ := by
  refine tendsto_nhds_unique (Quasi.tendsto_norm_ofQuasi _) ?_
  exact tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hm =>
    hx.norm_eq hn hm

/-- Coherent local observables are dense in the completed algebra. -/
theorem dense_local :
    Dense {a : ChainAlg | ∃ X : Family, ∃ hx : Local X, ofQuasi hx.quasi = a} := by
  intro a
  induction a using Completion.induction_on with
  | hp => exact isClosed_closure
  | ih x =>
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨Y, hy, h⟩ := x.quasi (ε/2) (by positivity)
    refine ⟨ofQuasi hy.quasi, ⟨Y, hy, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← ofQuasi_rep x, ← ofQuasi_sub]
    exact (le_of_tendsto (x.quasi.sub hy.quasi).tendsto_norm_ofQuasi h).trans_lt (by linarith)

/-- Fermion annihilators at the sites of the whole integer lattice. -/
def annihilate (x : ℤ) (s : Spin) : ChainAlg := ofQuasi (local_destroy x s).quasi

/-- The CAR hold exactly in the limiting algebra. Distinct integer sites
are distinct in every sufficiently large box. -/
theorem car_line : CAR annihilate := by
  constructor
  · intro x s y t
    unfold anti annihilate
    rw [← ofQuasi_mul, ← ofQuasi_mul, ← ofQuasi_add, ← ofQuasi_zero]
    exact ofQuasi_congr _ _ (Eventually.of_forall fun n =>
      (Fock.car_chain (2*n+1)).aa (site n x) s (site n y) t)
  · intro x s
    unfold anti annihilate
    rw [← ofQuasi_star, ← ofQuasi_mul, ← ofQuasi_mul, ← ofQuasi_add, ← ofQuasi_one]
    exact ofQuasi_congr _ _ (Eventually.of_forall fun n =>
      (Fock.car_chain (2*n+1)).diag (site n x) s)
  · intro x s y t hne
    unfold anti annihilate
    rw [← ofQuasi_star, ← ofQuasi_mul, ← ofQuasi_mul, ← ofQuasi_add, ← ofQuasi_zero]
    apply ofQuasi_congr
    filter_upwards [eventually_ge_atTop x.natAbs, eventually_ge_atTop y.natAbs] with n hx hy
    exact (Fock.car_chain (2*n+1)).off (site n x) s (site n y) t <|
      hne.imp_left fun h he => h <| site_inj (box_mono hx (mem_box_natAbs x))
        (box_mono hy (mem_box_natAbs y)) he

end Hubbard.Line

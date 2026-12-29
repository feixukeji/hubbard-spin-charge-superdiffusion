module

public import Hubbard.LineClustering
public import Hubbard.ChainCovariance
public import Hubbard.LineEntire

/-!
# Clustering for arbitrary local observables in the infinite chain

Spatial separation is measured between the supports of arbitrary elements
of the CAR algebras, including odd ones. The time-dependent observable is
approximated in operator norm by an element of a larger finite algebra.
The same inverse correlation length works on every bounded complex-time
disk. Only the prefactor depends on the disk and the two observables.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open CARTrace

variable {T U : Set ℤ} {a b : ChainAlg} {X Y : Family} {m l : ℕ}

/-- A star polynomial on a possibly infinite site set has a representative
whose finite-volume support eventually stays in that set. -/
theorem exists_supported_local (ha : a ∈ alg annihilate T) :
    ∃ X : Family, ∃ hx : Local X, ofQuasi hx.quasi = a ∧
      ∀ᶠ n in atTop, X n ∈ supp n T := by
  unfold alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem z h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    refine ⟨_, local_destroy i s, rfl, ?_⟩
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    apply gen_mem
    rwa [pos_site (box_mono hn (mem_box_natAbs _))]
  | algebraMap z =>
    refine ⟨_, Local.one.smul z, ?_, Eventually.of_forall fun n =>
      (supp n T).smul_mem (one_mem _) z⟩
    rw [ofQuasi_smul Quasi.one, ofQuasi_one, Algebra.algebraMap_eq_smul_one]
  | add _ _ _ _ ih ih' =>
    obtain ⟨X, hx, rfl, hm⟩ := ih
    obtain ⟨Y, hy, rfl, hn⟩ := ih'
    exact ⟨_, hx.add hy, ofQuasi_add hx.quasi hy.quasi,
      (hm.and hn).mono fun _ h => add_mem h.1 h.2⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨X, hx, rfl, hm⟩ := ih
    obtain ⟨Y, hy, rfl, hn⟩ := ih'
    exact ⟨_, hx.mul hy, ofQuasi_mul hx.quasi hy.quasi,
      (hm.and hn).mono fun _ h => mul_mem h.1 h.2⟩
  | star _ _ ih =>
    obtain ⟨X, hx, rfl, hm⟩ := ih
    exact ⟨_, hx.adjoint, ofQuasi_star hx.quasi, hm.mono fun _ h => star_mem h⟩

theorem translate_mem_alg (x : ℤ) (ha : a ∈ alg annihilate T)
    (ht : ∀ i ∈ T, i+x ∈ U) : translate x a ∈ alg annihilate U := by
  unfold alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem z h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    rw [translate_annihilate]
    exact CARTrace.gen_mem (ht i hi) s
  | algebraMap z =>
    rw [AlgHomClass.commutes]
    exact (alg annihilate U).algebraMap_mem z
  | add _ _ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | mul _ _ _ _ ih ih' => rw [map_mul]; exact mul_mem ih ih'
  | star _ _ ih => rw [map_star]; exact star_mem ih

variable (p : Model)

/-- Connected expectation in the infinite chain, in the stated order. -/
def chainCov (a b : ChainAlg) : ℂ := state p (a*b) - state p a * state p b

theorem norm_chainCov_le (a b : ChainAlg) :
    ‖chainCov p a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have h := norm_mul_le_of_le (norm_state_apply_le p a) (norm_state_apply_le p b)
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_state_apply_le p (a*b)).trans (norm_mul_le _ _)) h).trans
      (le_of_eq (by ring)))

theorem norm_chainCov_sub_le (a b c : ChainAlg) :
    ‖chainCov p a b - chainCov p a c‖ ≤ 2 * ‖a‖ * ‖b-c‖ := by
  have he : chainCov p a (b-c) = chainCov p a b - chainCov p a c := by
    simp only [chainCov, mul_sub, map_sub]
    ring
  rw [← he]
  exact norm_chainCov_le ..

theorem tendsto_chainCov (hx : Quasi X) (hy : Quasi Y) :
    Tendsto (fun n => cov p n (box n) (X n) (Y n)) atTop
      (𝓝 (chainCov p (ofQuasi hx) (ofQuasi hy))) := by
  rw [chainCov, ← ofQuasi_mul]
  exact ((hx.mul hy).tendsto_state p).sub ((hx.tendsto_state p).mul (hy.tendsto_state p))

/-- Static clustering on two separated site sets, in either order. -/
theorem chainCov_cluster {k : ℤ} {N : ℕ} (ha : a ∈ alg annihilate T)
    (hb : b ∈ alg annihilate U)
    (hgap : (T ⊆ Set.Iic k ∧ U ⊆ Set.Ioi (k+N-1)) ∨
            (T ⊆ Set.Ioi (k+N-1) ∧ U ⊆ Set.Iic k)) :
    ‖chainCov p a b‖ ≤ rate p ^ N * (2 * ‖a‖ * ‖b‖) := by
  obtain ⟨X, hx, rfl, hm⟩ := exists_supported_local ha
  obtain ⟨Y, hy, rfl, hn⟩ := exists_supported_local hb
  refine le_of_tendsto_of_tendsto (tendsto_chainCov p hx.quasi hy.quasi).norm
    (((hx.quasi.tendsto_norm_ofQuasi.const_mul 2).mul
      hy.quasi.tendsto_norm_ofQuasi).const_mul (rate p ^ N)) ?_
  filter_upwards [hm, hn] with n hX hY
  rcases hgap with h|h
  · exact cluster p (a := k) (box n) (supp_mono h.1 hX) (supp_mono h.2 hY)
  · exact cluster_rev p (a := k) (box n) (supp_mono h.1 hX) (supp_mono h.2 hY)

/-- Spatial clustering for the translate of any second box observable. -/
theorem chainCov_translate_cluster (ha : a ∈ alg annihilate (box m : Set ℤ))
    (hb : b ∈ alg annihilate (box l : Set ℤ)) (x : ℤ) (N : ℕ)
    (hgap : N = 0 ∨ m+l+N ≤ x.natAbs) :
    ‖chainCov p a (translate x b)‖ ≤ rate p ^ N * (2 * ‖a‖ * ‖b‖) := by
  rcases hgap with h|h
  · rw [h, pow_zero, one_mul, ← norm_translate x b]
    exact norm_chainCov_le ..
  have ht : translate x b ∈ alg annihilate (Set.Icc (x-l) (x+l)) := by
    refine translate_mem_alg x hb ?_
    simp only [Finset.mem_coe, mem_box, Set.mem_Icc]
    intros
    omega
  rw [← norm_translate x b]
  by_cases hx : 0 ≤ x
  · refine chainCov_cluster p (k := (m:ℤ)) ha ht (Or.inl ?_)
    constructor <;> intro i hi <;>
      simp only [Finset.mem_coe, mem_box, Set.mem_Icc, Set.mem_Iic, Set.mem_Ioi] at hi ⊢ <;>
      omega
  · refine chainCov_cluster p (k := -(m:ℤ)-N) ha ht (Or.inr ?_)
    constructor <;> intro i hi <;>
      simp only [Finset.mem_coe, mem_box, Set.mem_Icc, Set.mem_Iic, Set.mem_Ioi] at hi ⊢ <;>
      omega

/-- Explicit chain-norm truncation of an entire orbit. -/
theorem LocalAt.approx_localOrbit (hy : LocalAt l Y) (r : ℕ) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ∃ b ∈ alg annihilate (box (l+r+1) : Set ℤ),
      ‖localOrbit p (X := Y) ⟨l,hy⟩ z - b‖ ≤ localBound p l Y T * decayFactor p ^ r ∧
      ‖b‖ ≤ 2 * localBound p l Y T := by
  let hY : Local Y := ⟨l,hy⟩
  let w := Complex.I * z
  have hw : ‖w‖ ≤ T := by simpa [w] using hz
  let F : Family := fun n => conj p w n (box (l+r)) (Y n)
  have hf : LocalAt (l+r+1) F := hy.conj_box p w r
  have hF : Local F := ⟨l+r+1,hf⟩
  let b := ofQuasi hF.quasi
  let a := localOrbit p hY z
  have ha : ‖a‖ ≤ localBound p l Y T := by
    apply le_of_tendsto (hY.act_quasi p w).tendsto_norm_ofQuasi
    exact (eventually_ge_atTop l).mono fun _ hn => hy.act_le p hn hw
  have hd : ‖a - b‖ ≤ localBound p l Y T * decayFactor p ^ r := by
    change ‖ofQuasi (hY.act_quasi p w) - ofQuasi hF.quasi‖ ≤ _
    rw [← ofQuasi_sub]
    apply le_of_tendsto (Quasi.tendsto_norm_ofQuasi _)
    filter_upwards [eventually_ge_atTop l] with n hn
    exact (hy.act_sub_le p r hn hw).trans (mul_le_mul_of_nonneg_left (quarter_pow_le p r)
      (localBound_nonneg ..))
  refine ⟨b, hf.mem_alg, hd, ?_⟩
  have hle := mul_le_of_le_one_right (localBound_nonneg p l Y T)
    (pow_le_one₀ (decayFactor_pos p).le (decayFactor_lt_one p).le (n := r))
  have he := norm_le_norm_sub_add b a
  rw [norm_sub_rev] at he
  linarith

/-- The usable distance is split between truncation and static clustering. -/
def localClearance (m l : ℕ) (x : ℤ) : ℕ := (x.natAbs - (m+l+1)) / 2

theorem localClearance_exp_le (m l : ℕ) (x : ℤ) :
    decayFactor p ^ localClearance m l x ≤
      Real.exp (((m:ℝ)+l+2) * xi p) * Real.exp (-xi p * |(x:ℝ)|) := by
  have h : x.natAbs ≤ 2 * localClearance m l x + (m+l+2) := by unfold localClearance; omega
  have h' : |(x:ℝ)| ≤ 2 * (localClearance m l x : ℝ) + ((m:ℝ)+l+2) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  have he : Real.log (decayFactor p) = -2 * xi p := by unfold xi; ring
  rw [← Real.exp_add]
  calc
    _ = Real.exp ((localClearance m l x : ℝ) * Real.log (decayFactor p)) := by
      rw [Real.exp_nat_mul, Real.exp_log (decayFactor_pos p)]
    _ ≤ _ := by
      rw [Real.exp_le_exp, he]
      linarith [mul_le_mul_of_nonneg_left h' (xi_pos p).le]

/-- The first observable is arbitrary in its finite CAR algebra. The second
is evolved at an arbitrary complex physical time in the chosen disk. -/
theorem LocalAt.cluster_localOrbit (ha : a ∈ alg annihilate (box m : Set ℤ))
    (hy : LocalAt l Y) (x : ℤ) {z : ℂ} {T : ℝ} (hz : ‖z‖ ≤ T) :
    ‖chainCov p a (translate x (localOrbit p (X := Y) ⟨l,hy⟩ z))‖ ≤
      (6 * ‖a‖ * localBound p l Y T * Real.exp (((m:ℝ)+l+2) * xi p)) *
      Real.exp (-xi p * |(x:ℝ)|) := by
  let r := localClearance m l x
  let c := localOrbit p (X := Y) ⟨l,hy⟩ z
  let L := localBound p l Y T
  have hL : 0 ≤ L := localBound_nonneg ..
  obtain ⟨b, hb, hd, hn⟩ := hy.approx_localOrbit p r hz
  have hg : r = 0 ∨ m+(l+r+1)+r ≤ x.natAbs := by unfold r localClearance; omega
  have h₁ : ‖chainCov p a (translate x c) - chainCov p a (translate x b)‖ ≤
      2 * ‖a‖ * (L * decayFactor p ^ r) := by
    apply (norm_chainCov_sub_le p _ _ _).trans
    rw [← map_sub, norm_translate]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have h₂ : ‖chainCov p a (translate x b)‖ ≤ decayFactor p ^ r * (2 * ‖a‖ * (2*L)) := by
    apply (chainCov_translate_cluster p ha hb x r hg).trans
    have hp := decayFactor_pos p
    exact mul_le_mul (rate_pow_le p r) (mul_le_mul_of_nonneg_left hn (by positivity))
      (by positivity) (by positivity)
  refine (norm_le_norm_sub_add _ (chainCov p a (translate x b))).trans
    ((add_le_add h₁ h₂).trans ?_)
  calc
    _ = 6 * ‖a‖ * L * decayFactor p ^ r := by ring
    _ ≤ _ := by
      rw [mul_assoc (6 * ‖a‖ * localBound p l Y T)]
      exact mul_le_mul_of_nonneg_left (localClearance_exp_le p m l x) (by positivity)

/-- Exponential clustering on each compact complex-time disk, with inverse
length fixed by the Hamiltonian and temperature alone. -/
theorem Local.cluster_localOrbit (hx : Local X) (hy : Local Y) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ z : ℂ, ‖z‖ ≤ T →
      ‖state p (ofQuasi hx.quasi * translate x (localOrbit p hy z)) -
        state p (ofQuasi hx.quasi) * state p (translate x (localOrbit p hy z))‖ ≤
        A * Real.exp (-xi p * |(x:ℝ)|) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨l, hl⟩ := hy
  let a := ofQuasi (Local.quasi (X := X) ⟨m,hm⟩)
  let A := 6 * ‖a‖ * localBound p l Y T * Real.exp (((m:ℝ)+l+2) * xi p)
  have hA : 0 ≤ A := by
    have := localBound_nonneg p l Y T
    unfold A
    positivity
  refine ⟨A+1, by positivity, ?_⟩
  intro x z hz
  exact (hl.cluster_localOrbit p hm.mem_alg x hz).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

/-- The real-time statement uses the completed automorphism group. -/
theorem Local.cluster_flow (hx : Local X) (hy : Local Y) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ t : ℝ, |t| ≤ T →
      ‖state p (ofQuasi hx.quasi * translate x (flow p t (ofQuasi hy.quasi))) -
        state p (ofQuasi hx.quasi) * state p (translate x (flow p t (ofQuasi hy.quasi)))‖ ≤
        A * Real.exp (-xi p * |(x:ℝ)|) := by
  obtain ⟨A,hA,h⟩ := hx.cluster_localOrbit p hy T
  refine ⟨A,hA,fun x t ht => ?_⟩
  rw [← localOrbit_real]
  exact h x t (by simpa using ht)

end Hubbard.Line

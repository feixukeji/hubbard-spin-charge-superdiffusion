module

public import Hubbard.TraceSystem

/-!
# Reality of the Brownian trace coefficients

Exchanging the two auxiliary indices in each level gives entrywise
conjugation, with a minus sign off the auxiliary diagonal. The signs
at an intermediate index cancel in matrix multiplication. This symmetry
holds on every Euler mesh and passes to the almost sure limit.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ComplexConjugate
namespace Hubbard.TraceSystem
open Line RingSeries TraceBrownian TraceReplica

namespace Reality

def sign (i j : Fin 2) : ℂ := if i = j then 1 else -1

theorem sign_mul (i j k : Fin 2) : sign i j * sign j k = sign i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sign]

section Matrices
variable {ι : Type*} {σ : Equiv.Perm ι} {a : ι → Fin 2} {A B : Matrix ι ι ℂ}

/-- `σ` exchanges the auxiliary indices, and `a` reads the auxiliary
index. The same formula applies to one block and to the full matrix. -/
def Symmetry (σ : Equiv.Perm ι) (a : ι → Fin 2) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, conj (A i j) = sign (a i) (a j) * A (σ i) (σ j)

theorem Symmetry.one [DecidableEq ι] (σ : Equiv.Perm ι) (a : ι → Fin 2) :
    Symmetry σ a 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,σ.apply_eq_iff_eq,h,sign]

theorem Symmetry.add (hA : Symmetry σ a A) (hB : Symmetry σ a B) :
    Symmetry σ a (A+B) := by
  intro i j
  rw [Matrix.add_apply,map_add,hA,hB,Matrix.add_apply,mul_add]

theorem Symmetry.smul (hA : Symmetry σ a A) {c : ℂ} (hc : conj c = c) :
    Symmetry σ a (c • A) := by
  intro i j
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,hc,hA,mul_left_comm]

theorem Symmetry.sum {β : Type*} (s : Finset β) (f : β → Matrix ι ι ℂ)
    (h : ∀ t ∈ s, Symmetry σ a (f t)) : Symmetry σ a (∑ t ∈ s, f t) := by
  intro i j
  rw [Matrix.sum_apply,map_sum,Matrix.sum_apply,Finset.mul_sum]
  exact sum_congr rfl fun t ht => h t ht i j

theorem Symmetry.mul [Fintype ι] (hA : Symmetry σ a A) (hB : Symmetry σ a B) :
    Symmetry σ a (A*B) := by
  intro i j
  rw [Matrix.mul_apply,map_sum,Matrix.mul_apply,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun k => sign (a i) (a j) * (A (σ i) k * B k (σ j))))
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,hA,hB,← sign_mul (a i) (a k) (a j)]
  ring

variable [DecidableEq ι] {V : Fin 3 → Matrix ι ι ℂ}

theorem Symmetry.euler_step (hA : Symmetry σ a A) (hV : ∀ l, Symmetry σ a (V l))
    (N : ℕ) (x : Fin 3 → ℝ) : Symmetry σ a (step A V N x) := by
  have he : step A V N x = 1 + (N:ℂ)⁻¹ • A + ∑ l, (x l:ℂ) • V l := by
    ext i j
    simp only [step,affine,Matrix.of_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
  rw [he]
  exact ((Symmetry.one σ a).add (hA.smul (by simp))).add
    (Symmetry.sum _ _ fun l _ => (hV l).smul (Complex.conj_ofReal _))

variable [Fintype ι]

theorem Symmetry.euler (hA : Symmetry σ a A) (hV : ∀ l, Symmetry σ a (V l))
    (N : ℕ) (ω : Ω) : Symmetry σ a (E A V N ω) := by
  rw [E,P]
  refine List.prod_induction (Symmetry σ a) (fun _ _ => Symmetry.mul) (Symmetry.one σ a) ?_
  intro M hM
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hM
  exact hA.euler_step hV N (inc N t ω)

theorem Symmetry.ae_solution [Nonempty ι] (hA : Symmetry σ a A)
    (hV : ∀ l, Symmetry σ a (V l)) :
    ∀ᵐ ω ∂prob, Symmetry σ a (solution A V ω) := by
  filter_upwards [ae_tendsto_solution A V] with ω hω
  intro i j
  refine tendsto_nhds_unique (Complex.continuous_conj.continuousAt.tendsto.comp (hω i j)) ?_
  exact ((hω (σ i) (σ j)).const_mul (sign (a i) (a j))).congr fun n =>
    (hA.euler hV (2^n) ω i j).symm

end Matrices

def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def flipLevel (K : ℕ) : Equiv.Perm (Level K) :=
  (Equiv.refl (Fin (K+1))).prodCongr swap

theorem flip_fst {K : ℕ} (x : Level K) : (flipLevel K x).1 = x.1 := rfl
theorem flip_snd {K : ℕ} (x : Level K) : (flipLevel K x).2 = swap x.2 := rfl

theorem basis (u : Axis) : Symmetry swap id (Insertion.e u) := by
  intro i j
  cases u <;> fin_cases i <;> fin_cases j <;>
    simp [sign,swap,Insertion.e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux,map_ofNat]

theorem drift_block (ξ : ℝ) : Symmetry swap id (driftBlock ξ) := by
  have hs : Symmetry swap id RingLocalGenerator.squares :=
    Symmetry.sum Insertion.axes _ fun u _ => (basis u).mul (basis u)
  exact (hs.smul (c := 1/2) (by simp [map_ofNat])).add ((basis .z).smul (Complex.conj_ofReal ξ))

theorem drift (K : ℕ) (ξ : ℝ) : Symmetry (flipLevel K) Prod.snd (D K false ξ) := by
  intro x y
  by_cases h : x.1.val + 2 = y.1.val
  · simp [D,flip_fst,flip_snd,h]
    exact drift_block ξ x.2 y.2
  · simp [D,flip_fst,h]

theorem diffusion (K : ℕ) (l : Fin 3) :
    Symmetry (flipLevel K) Prod.snd (noise K false l) := by
  intro x y
  by_cases h : x.1.val + 1 = y.1.val
  · simp [noise,flip_fst,flip_snd,h,vectorEntry,diagSlot,RingCrossGenerator.c]
    exact basis _ x.2 y.2
  · simp [noise,flip_fst,h]

end Reality

/-- Within every coefficient block the diagonal entries are conjugates
and the two off-diagonal entries are negative conjugates. -/
theorem coeff_conj (K q : ℕ) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, ∀ i j : Fin 2, star (coeff K false ξ ω q i j) =
      Reality.sign i j * coeff K false ξ ω q (Reality.swap i) (Reality.swap j) := by
  filter_upwards [(Reality.drift K ξ).ae_solution (Reality.diffusion K)] with ω hω
  exact fun i j => hω (0,i) (readLevel K q j)

theorem X_real (q : ℕ) (ξ : ℝ) :
    ∀ᵐ ω ∂prob, star (X q ξ ω) = X q ξ ω := by
  filter_upwards [coeff_conj q q ξ] with ω hω
  rw [X,star_sum]
  refine Eq.trans ?_ (Equiv.sum_comp Reality.swap (fun i => coeff q false ξ ω q i i))
  exact sum_congr rfl fun i _ => by simpa only [Reality.sign,ite_true,one_mul] using hω i i

/-- At cutoff zero neither the drift nor the noise can advance the level.
Every Euler product is the identity, even on exceptional paths. -/
theorem X_zero (ξ : ℝ) (ω : Ω) : X 0 ξ ω = 2 := by
  have hs (N : ℕ) (x : Fin 3 → ℝ) : step (D 0 false ξ) (noise 0 false) N x = 1 := by
    apply Matrix.ext
    intro i j
    simp [step,affine,D,noise]
  have he (N : ℕ) : E (D 0 false ξ) (noise 0 false) N ω = 1 := by
    simp only [E,P,hs,List.ofFn_const,List.prod_replicate,one_pow]
  have hc (i : Fin 2) : coeff 0 false ξ ω 0 i i = 1 := by
    rw [coeff,solution,Matrix.of_apply]
    apply Tendsto.limUnder_eq
    simp only [he,show readLevel 0 0 i = (0,i) from rfl,Matrix.one_apply_eq]
    exact tendsto_const_nhds
  rw [X,Fin.sum_univ_two,hc,hc,one_add_one_eq_two]

end Hubbard.TraceSystem

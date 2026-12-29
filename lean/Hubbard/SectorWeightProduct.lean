module

public import Hubbard.SectorWeightSymmetry
public import Hubbard.EvenCAR

/-!
# Independence on two disjoint open intervals

The Hamiltonians and the sector projections are embedded into the physical
Fock algebra. Multiplicativity of the normalized CAR trace yields the product
of the two actual open-chain probabilities.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Sector
open Fock Line CARTrace Thermal

variable {n L : ℕ} (p : Model) (s q : Bool)

def halfH (e : Fin n → Fin L) : Chain.Space L :=
  hamiltonian (fun i => annihilator (e i)) Finset.univ (Chain.openBonds n) p.U p.μ p.h

def halfP (e : Fin n → Fin L) (z : ℤ × ℤ) : Chain.Space L :=
  projection s q (fun i => annihilator (e i)) z

theorem halfH_match (e : Fin n → Fin L) :
    Matches annihilator (fun i => annihilator (e i)) Set.univ
      (Chain.H n p.U p.μ p.h) (halfH p e) := by
  let c := fun i => annihilator (e i)
  have hk (x y : Fin n) (a : Spin) : Matches annihilator c Set.univ
      (hop annihilator x y a) (hop c x y a) :=
    (Matches.gen (Set.mem_univ x) a).star.mul (Matches.gen (Set.mem_univ y) a)
  rw [Chain.H, halfH, hamiltonian, hamiltonian]
  refine Matches.sub (Matches.sub (Matches.add (Matches.neg (Matches.sum ?_))
    (Matches.smul (Matches.sum ?_) _)) (Matches.smul (Matches.sum ?_) _))
    (Matches.smul (Matches.sum ?_) _)
  · rintro ⟨x,y⟩ _
    exact ((hk x y .up).add (hk x y .down)).add ((hk y x .up).add (hk y x .down))
  · intro i _
    have hh (a : Spin) := (hk i i a).sub (Matches.one.smul (1/2))
    exact (hh .up).mul (hh .down)
  · intro i _
    exact (((hk i i .up).add (hk i i .down)).sub Matches.one).smul _
  · intro i _
    exact ((hk i i .up).sub (hk i i .down)).smul _

theorem halfH_mem (e : Fin n → Fin L) :
    halfH p e ∈ evenAlg annihilator (Set.range e) := by
  let S := evenAlg annihilator (Set.range e)
  have hh (i j : Fin n) (a : Spin) :
      hop (fun i => annihilator (e i)) i j a ∈ S :=
    hop_even (Set.mem_range_self i) (Set.mem_range_self j) a
  apply sub_mem
  · apply sub_mem
    · apply add_mem
      · refine neg_mem (sum_mem fun b _ => ?_)
        exact add_mem (add_mem (hh b.1 b.2 .up) (hh b.1 b.2 .down))
          (add_mem (hh b.2 b.1 .up) (hh b.2 b.1 .down))
      · refine S.smul_mem (sum_mem fun i _ => ?_) _
        exact mul_mem (sub_mem (hh i i .up) (S.smul_mem (one_mem _) _))
          (sub_mem (hh i i .down) (S.smul_mem (one_mem _) _))
    · exact S.smul_mem (sum_mem fun i _ => density_even (Set.mem_range_self i) .charge) _
  · exact S.smul_mem (sum_mem fun i _ => density_even (Set.mem_range_self i) .spin) _

theorem halfP_mem (e : Fin n → Fin L) (z : ℤ × ℤ) :
    halfP s q e z ∈ evenAlg annihilator (Set.range e) := by
  have hm (b : Bool) (j : Channel) :
      total b j (fun i => annihilator (e i)) ∈ evenAlg annihilator (Set.range e) := by
    rw [total]
    split
    · refine (evenAlg _ _).smul_mem (sum_mem fun i _ => ?_) _
      cases j
      · exact density_even (Set.mem_range_self i) .spin
      · exact density_even (Set.mem_range_self i) .charge
    · exact zero_mem _
  exact mul_mem (pick_mem _ _ (hm s .spin)) (pick_mem _ _ (hm q .charge))

theorem half_expect (e : Fin n ↪ Fin L) (z : ℤ × ℤ) :
    gibbs p.β (halfH p e) (halfP s q e z) = weight s q n p.β p.U p.μ p.h z :=
  ((halfH_match p e).gibbs_eq (projection_match s q _ z)
    (car_chain n) ((car_chain L).reindex e) p.β).symm

theorem gibbs_split {A B X Y : Chain.Space L} {S T : Set (Fin L)}
    (hd : Disjoint S T) (ha : A ∈ evenAlg annihilator S) (hb : B ∈ evenAlg annihilator T)
    (hx : X ∈ evenAlg annihilator S) (hy : Y ∈ evenAlg annihilator T) (β : ℝ) :
    gibbs β (A+B) (X*Y) = gibbs β A X * gibbs β B Y := by
  have hc := even_comm (car_chain L) hd ha (evenAlg_le hb)
  have he : boltzmann β (A+B) = boltzmann β A * boltzmann β B := by
    rw [boltzmann, smul_add, Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)]
    rfl
  have hu : boltzmann β A ∈ alg annihilator S :=
    CARTrace.exp_mem ((alg _ _).smul_mem (evenAlg_le ha) _)
  have hv : boltzmann β B ∈ alg annihilator T :=
    CARTrace.exp_mem ((alg _ _).smul_mem (evenAlg_le hb) _)
  have hvx : boltzmann β B * X = X * boltzmann β B :=
    (even_comm (car_chain L) hd hx hv).symm.eq
  have haux : boltzmann β A * boltzmann β B * (X * Y) =
      boltzmann β A * X * (boltzmann β B * Y) := by
    rw [mul_assoc, ← mul_assoc (boltzmann β B), hvx, mul_assoc, mul_assoc]
  rw [gibbs, gibbs, gibbs, partition, partition, partition, he,
    ← tau_ratio, ← tau_ratio, ← tau_ratio, haux,
    tau_mul (car_chain L) hd (mul_mem hu (evenAlg_le hx)) (mul_mem hv (evenAlg_le hy)),
    tau_mul (car_chain L) hd hu hv, div_mul_div_comm]

theorem half_product (e f : Fin n ↪ Fin L) (hd : Disjoint (Set.range e) (Set.range f))
    (z w : ℤ × ℤ) :
    gibbs p.β (halfH p e + halfH p f) (halfP s q e z * halfP s q f w) =
      weight s q n p.β p.U p.μ p.h z * weight s q n p.β p.U p.μ p.h w := by
  rw [gibbs_split hd (halfH_mem p e) (halfH_mem p f) (halfP_mem s q e z) (halfP_mem s q f w),
    half_expect, half_expect]

end Hubbard.Sector

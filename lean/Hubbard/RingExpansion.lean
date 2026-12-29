module

public import Hubbard.RingMarked
public import Hubbard.RingTestMatrix
public import Hubbard.RingReflection

/-!
# Expansions into ordered words on the even ring

The parameter `b` allows the admissible positions of all letters to depend
on a previously chosen interval. The operators themselves are independent
of `b`. The degree is an upper bound; the normalization of each summand
uses its actual degree. A mark requires an additional centred letter in
degree four, or a letter in degree at least five.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMarked

variable {n : ℕ} [NeZero n]

def scale (n d : ℕ) : ℂ := (((Real.sqrt ((2*n:ℕ):ℝ))⁻¹ : ℝ) : ℂ)^d

def Letter (p : Model) (B : ℝ) (m : Bool) (d : ℕ) (A : Chain.Space (2*n)) : Prop :=
  A ∈ CARTrace.evenAlg Fock.annihilator {i | pos (addSite (2*n) i) ∈ box 6} ∧
    ‖A‖ ≤ B ∧ 0 < d ∧ (m = true → 4 ≤ d) ∧
    (d = 1 ∨ m = true ∧ d = 4 → ringExpect p A = 0) ∧
    (d = 1 → ∃ x, RingReflection.Match x A A)

inductive Expansion (p : Model) (B : ℝ) {ι : Type} :
    Bool → ℕ → ℝ → (ι → Chain.Space (2*n)) → Prop
  | zero {m d} : Expansion p B m d 0 (fun _ => 0)
  | add {m d c e F G} : Expansion p B m d c F → Expansion p B m d e G →
      Expansion p B m d (c+e) (fun b => F b + G b)
  | mono {m d d' c c' F} : Expansion p B m d c F → d ≤ d' → c ≤ c' →
      Expansion p B m d' c' F
  | atom {m d k} (A : Fin k → Chain.Space (2*n)) (q : Fin k → ℕ) (t : Fin k → Bool)
      (w : ι → (Fin k → Fin (2*n)) → ℂ)
      (ha : ∀ i, Letter p B (t i) (q i) (A i))
      (hd : ∑ i, q i ≤ d) (hm : m = true → ∃ i, t i = true)
      (hw : ∀ b f, ‖w b f‖ ≤ 1) :
      Expansion p B m d 1 (fun b => scale n (∑ i, q i) • weighted A (w b))

end Hubbard.Line.RingMarked

module

public import Hubbard.CubicGeometry
public import Hubbard.CubicContraction
public import Hubbard.CubicMass
public import Hubbard.CubicPhysical

/-!
# Physical nodes of the cubic recursion

Each node stores the old spins, the direction and position of the current,
the real coefficient, its shifted Gevrey majorant and the geometry of its
support. The uniform logarithmic depth bound also applies to a child
whose scale has already fallen below one.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line.Cubic

structure Node (R ρ : ℝ) where
  m : ℕ
  g : ℕ
  d : ℝ
  M : ℝ
  b : Axis
  a : Fin m → Axis
  f : Profile m
  geo : Geometry R (R^(1/4:ℝ)) d g f
  depth : (m:ℝ)+1 ≤ 10*Real.log R
  coeff : CoeffBound none (ρ*d) f M

variable {R ρ C B : ℝ} {p : Model}

def Node.J (p : Model) (x : Node R ρ) : LineHilbert p :=
  physicalWord p R x.f x.b x.a

def ActiveStep (p : Model) {C : ℝ} (P : GainParameters C) (B : ℝ)
    (x : Node R ρ) : Prop :=
  ∃ (r : ℕ) (child : Fin r → Node R ρ) (index : Fin r → ℕ) (U E : LineHilbert p),
    (yangianFlow p).Generates U (x.J p + (∑ i, (child i).J p) + E) ∧
    ‖U‖ ≤ B*x.d*x.M ∧
    ‖E‖ ≤ B*R^(-1/8:ℝ)*x.M ∧
    (∀ i, (child i).d = childScale P.K P.ε x.d (index i)) ∧
    ∀ n, (∑ i : Fin r with index i = n, (child i).M) ≤
      multiplier C P.K P.ε * decay n * x.M

theorem Node.span (x : Node R ρ) : SpanBound R x.f := by
  intro y hy i j
  exact (x.geo.span y hy i j).trans (sub_le_self R x.geo.pos.le)

theorem Node.scale_pos (x : Node R ρ) : 0 < R := x.geo.pos.trans_le x.geo.bound

theorem Node.norm_bound (x : Node R ρ) (hr : PhysicalScale p 10 1 R) :
    ‖x.J p‖ ≤ physicalCost p * x.M :=
  hr.physicalWord_bound x.depth x.geo.slot x.coeff.grid x.span x.geo.ordered
    (by linarith [x.scale_pos]) (by rw [one_mul]; exact le_max_right ..) x.b x.a

theorem Node.active_depth (x : Node R ρ) (hlog : 1 ≤ Real.log R)
    (h : R ^ (1/2:ℝ) < x.d) : ((x.m+2:ℕ):ℝ) + 1 ≤ 10*Real.log R := by
  have hR : 1 ≤ R := by linarith [Real.log_le_sub_one_of_pos x.scale_pos]
  have hd : 1 ≤ x.d := (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 1/2)).trans h.le
  have hm := x.geo.depth_of_one_le hd
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) x.m)]

def Node.next (x : Node R ρ) (hlog : 1 ≤ Real.log R) (h : R ^ (1/2:ℝ) < x.d)
    {g : ℕ} {d M : ℝ} {f : Profile (x.m+2)}
    (geo : Geometry R (R^(1/4:ℝ)) d g f) (coeff : CoeffBound none (ρ*d) f M)
    (b : Axis) (a : Fin (x.m+2) → Axis) : Node R ρ where
  m := x.m+2
  g := g
  d := d
  M := M
  b := b
  a := a
  f := f
  geo := geo
  depth := x.active_depth hlog h
  coeff := coeff

end Hubbard.Line.Cubic

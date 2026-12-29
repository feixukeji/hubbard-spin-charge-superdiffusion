module

public import Hubbard.CubicNode
public import Hubbard.CubicRootMass

/-!
# From the physical one-step identity to a cubic recursion

The root is a single bond current. The bound for a stopped word follows
from the many-point estimate on the infinite chain. The active children
can be indexed by any finite type, including a finite subtype of layers.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line.Cubic

variable {R ρ C B B' : ℝ} {p : Model} {P : GainParameters C} {x : Node R ρ}

theorem ActiveStep.of_fintype {β : Type} [Fintype β]
    (child : β → Node R ρ) (index : β → ℕ) (U E : LineHilbert p)
    (hU : (yangianFlow p).Generates U (x.J p + (∑ i, (child i).J p) + E))
    (hu : ‖U‖ ≤ B*x.d*x.M) (he : ‖E‖ ≤ B*R^(-1/8:ℝ)*x.M)
    (hd : ∀ i, (child i).d = childScale P.K P.ε x.d (index i))
    (hm : ∀ n, (∑ i : β with index i = n, (child i).M) ≤
      multiplier C P.K P.ε * decay n * x.M) : ActiveStep p P B x := by
  let e := (Fintype.equivFin β).symm
  refine ⟨_,fun i => child (e i),fun i => index (e i),U,E,?_,hu,he,fun i => hd (e i),?_⟩
  · rwa [e.sum_comp (fun i => (child i).J p)]
  · intro n
    have h := hm n
    rw [Finset.sum_filter] at h ⊢
    rwa [e.sum_comp (fun i => if index i = n then (child i).M else 0)]

theorem ActiveStep.mono (h : ActiveStep p P B x) (hB : B ≤ B') :
    ActiveStep p P B' x := by
  obtain ⟨r,child,index,U,E,hU,hu,he,hd,hm⟩ := h
  have hr := x.scale_pos
  have hm' := x.coeff.nonneg
  have hd' := x.geo.pos
  refine ⟨r,child,index,U,E,hU,hu.trans ?_,he.trans ?_,hd,hm⟩ <;> gcongr

theorem physicalWord_root (p : Model) (R : ℝ) (a : Fin 0 → Axis) :
    physicalWord p R (fun _ : Option (Fin 0) → ℝ => 1) .z a = lineCurrent p .spin 0 := by
  have h : box 0 R = {(0 : OldSites 0)} := by
    ext y
    exact iff_of_true (mem_box (fun i => Fin.elim0 i))
      (Finset.mem_singleton.mpr (Subsingleton.elim _ _))
  rw [physicalWord,h,Finset.sum_singleton,currentWord,slice]
  simp only [Complex.ofReal_one,one_smul,Many.spinWord,List.ofFn_zero,List.prod_nil,mul_one]
  rw [lineCurrent_at_zero]
  exact project_eq (local_mem_span p (currentAt_local .spin 0))

def Node.root (hR : 0 < R) (hlog : 1 ≤ Real.log R) (hρ : 0 < ρ) : Node R ρ where
  m := 0
  g := 0
  d := R
  M := 1
  b := .z
  a := Fin.elim0
  f := fun _ => 1
  geo := Geometry.root hR _ _
  depth := by push_cast; linarith
  coeff := CoeffBound.one none (mul_pos hρ hR)

theorem Node.root_J (p : Model) (hR : 0 < R) (hlog : 1 ≤ Real.log R) (hρ : 0 < ρ) :
    (root hR hlog hρ).J p = lineCurrent p .spin 0 :=
  physicalWord_root p R Fin.elim0

def Node.steps (P : GainParameters C) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hR : 0 < R) (hlog : 1 ≤ Real.log R) (hr : PhysicalScale p 10 1 R)
    (hstep : ∀ x : Node R ρ, R ^ (1/2:ℝ) < x.d → ActiveStep p P B x) :
    CubicSteps (yangianFlow p) R P.κ (max (physicalCost p) B) :=
  P.steps (yangianFlow p) hC (root hR hlog hρ) (J p) Node.d Node.M
    (root_J p hR hlog hρ) rfl rfl
    (fun y => y.geo.pos) (fun y => y.geo.bound) (fun y => y.coeff.nonneg)
    (fun y _ => (y.norm_bound hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) y.coeff.nonneg))
    (fun y hy => (hstep y hy).mono (le_max_right ..))

theorem control_of_activeSteps (P : GainParameters C) (hh : p.h = 0)
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hstep : ∀ᶠ R : ℝ in atTop, ∀ x : Node R ρ,
      R ^ (1/2:ℝ) < x.d → ActiveStep p P B x) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ R : ℝ in atTop, Nonempty (CubicSteps (yangianFlow p) R κ D) := by
  refine ⟨P.κ,P.kappa_pos,P.kappa_small.le,max (physicalCost p) B,
    (physicalCost_pos p).le.trans (le_max_left ..),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    physicalScale p hh (show (0:ℝ) < 10 by norm_num) (show (0:ℝ) < 1 by norm_num),
    hstep] with R hR hlog hr hs
  exact ⟨Node.steps P hC hρ hR hlog hr hs⟩

end Hubbard.Line.Cubic

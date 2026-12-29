module

public import Hubbard.YangianDelta
public import Hubbard.LineModeEntire

/-!
# Bulk Yangian identities in the quasi-local algebra

These are equalities of elements of the infinite CAR algebra, before
applying the momentum seminorm. The control on finite representatives
is eventual equality, with no error terms.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Filter Topology

variable (p : Model) (x y : ℤ)

def KOp : ChainAlg := ofQuasi (KAt_local x).quasi
def AOp : ChainAlg := ofQuasi (AAt_local x).quasi
def COp : ChainAlg := ofQuasi (CAt_local x y).quasi
def JSOp : ChainAlg := ofQuasi (JSAt_local x y).quasi

@[simp] theorem translate_KOp (a : ℤ) : translate a (KOp x) = KOp (x+a) :=
  translate_ofQuasi (KAt_translates x a) (KAt_local _) (KAt_local _)

@[simp] theorem translate_JSOp (a : ℤ) : translate a (JSOp x y) = JSOp (x+a) (y+a) :=
  translate_ofQuasi (JSAt_translates x y a) (JSAt_local _ _) (JSAt_local _ _)

theorem spinCurrentOp_delta :
    Complex.I • ofQuasi ((currentAt_local .spin x).delta_local p).quasi =
      KOp x - KOp (x-1) - (p.U:ℂ) • AOp x := by
  rw [KOp, KOp, AOp, ← ofQuasi_smul, ← ofQuasi_sub, ← ofQuasi_smul, ← ofQuasi_sub]
  exact ofQuasi_congr _ _ ((eventually_ge_atTop (x.natAbs+2)).mono
    fun _ hn => spinCurrentAt_delta p x hn)

theorem COp_delta_one (hf : p.h = 0) :
    Complex.I • ofQuasi ((CAt_local x (x+1)).delta_local p).quasi =
      JSOp (x-1) (x+1) + JSOp (x+1) x + AOp x := by
  rw [JSOp, JSOp, AOp, ← ofQuasi_smul, ← ofQuasi_add, ← ofQuasi_add]
  exact ofQuasi_congr _ _ ((eventually_ge_atTop (x.natAbs+2)).mono
    fun _ hn => CAt_delta_one p x hf hn)

theorem COp_delta_far (hf : p.h = 0) (hxy : x+1 < y) :
    Complex.I • ofQuasi ((CAt_local x y).delta_local p).quasi =
      JSOp (x-1) y + JSOp y x - (JSOp x y + JSOp (y-1) x) := by
  rw [JSOp, JSOp, JSOp, JSOp, ← ofQuasi_smul, ← ofQuasi_add,
    ← ofQuasi_add, ← ofQuasi_sub]
  apply ofQuasi_congr
  filter_upwards [eventually_ge_atTop (x.natAbs+1), eventually_ge_atTop (y.natAbs+1)]
    with n hx hy
  exact CAt_delta_far p x y hf hxy hx hy

theorem spinCurrentOp_derivative (t : ℝ) :
    HasDerivAt (fun s => flow p s (currentOp .spin x))
      (flow p t (KOp x - KOp (x-1) - (p.U:ℂ) • AOp x)) t := by
  rw [← spinCurrentOp_delta, map_smul]
  exact currentOp_hasDerivAt _ _ _ _

theorem COp_derivative_one (hf : p.h = 0) (t : ℝ) :
    HasDerivAt (fun s => flow p s (COp x (x+1)))
      (flow p t (JSOp (x-1) (x+1) + JSOp (x+1) x + AOp x)) t := by
  rw [← COp_delta_one _ _ hf, map_smul]
  exact (CAt_local _ _).hasDerivAt_flow p t

theorem COp_derivative_far (hf : p.h = 0) (hxy : x+1 < y) (t : ℝ) :
    HasDerivAt (fun s => flow p s (COp x y))
      (flow p t (JSOp (x-1) y + JSOp y x - (JSOp x y + JSOp (y-1) x))) t := by
  rw [← COp_delta_far _ _ _ hf hxy, map_smul]
  exact (CAt_local _ _).hasDerivAt_flow p t

theorem KOp_mem : KOp x ∈ lineSpan p := local_mem_span p (KAt_local x)
theorem AOp_mem : AOp x ∈ lineSpan p := local_mem_span p (AAt_local x)
theorem COp_mem : COp x y ∈ lineSpan p := local_mem_span p (CAt_local x y)
theorem JSOp_mem : JSOp x y ∈ lineSpan p := local_mem_span p (JSAt_local x y)

theorem mode_derivative_of_delta {X : Family} (hx : Local X)
    {b : ChainAlg} (hb : b ∈ lineSpan p)
    (hd : Complex.I • ofQuasi (hx.delta_local p).quasi = b) :
    HasDerivAt (fun s => modeFlow p 0 s (vector p 0 (local_mem_span p hx)))
      (vector p 0 hb) 0 := by
  subst b
  rw [vector_smul]
  simpa only [modeFlow_zero] using hx.hasDerivAt_modeFlow p 0 0

end Hubbard.Line

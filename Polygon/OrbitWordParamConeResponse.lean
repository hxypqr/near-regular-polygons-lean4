import Polygon.OrbitWordParamConeMoments

/-! # Explicit evaluation of a region response without a wave-kernel hypothesis -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

variable {m : FilterMask} {v : Ambient} {J : ℝ → Plane → Plane → ℝ}

def integrate (J : ℝ → Plane → Plane → ℝ) (m : FilterMask) (v : Ambient)
    (a : ℝ) (x : Plane) := ∫ y, (J a x y : ℂ) * (m.multiplier v) y

open scoped Classical in
def heat (J : ℝ → Plane → Plane → ℝ) (m : FilterMask) (v : Ambient)
    (a : ℝ) : Ambient :=
  if h : MemLp (integrate J m v a) 2 volume then h.toLp _ else 0

def response (J : ℝ → Plane → Plane → ℝ) (m : FilterMask) (v : Ambient)
    (t : ℝ) : Ambient :=
  limUnder atTop (approximate (heat J m v) t)

theorem member (h : Region.Response J m v f) (a : ℝ) (ha : 0 < a) :
    MemLp (integrate J m v a) 2 volume :=
  (Lp.memLp (∫ s, coeff a s • f s)).ae_eq (h.2.2.2 a ha)

theorem heat_eq (h : Region.Response J m v f) (a : ℝ) (ha : 0 < a) :
    heat J m v a = ∫ s, coeff a s • f s := by
  rw [heat,dif_pos (member h a ha)]
  apply Lp.ext
  filter_upwards [(member h a ha).coeFn_toLp,h.2.2.2 a ha] with x hx hy using hx.trans hy.symm

theorem response_limit (h : Region.Response J m v f) (t : ℝ) :
    Tendsto (approximate (heat J m v) t) atTop (𝓝 (f t)) := by
  obtain ⟨B,hB⟩ := h.2.2.1
  exact strong_limit h.1 h.2.1 hB (heat_eq h) t

theorem response_eq (h : Region.Response J m v f) :
    response J m v = f := funext fun t => (response_limit h t).limUnder_eq

theorem satisfies (h : Region.Response J m v f) :
    Region.Response J m v (response J m v) := by
  rw [response_eq h]
  exact h


end Polygon.Hexagon.Packet.Spectral.Recovery

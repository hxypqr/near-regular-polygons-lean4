import Polygon.OrbitHexWaveSommerfeldMovingStrong
import Polygon.OrbitHexWaveSommerfeldMovingJoint

/-! Strong time derivatives for a moving compact spatial window. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


/-- A scalar taper together with its first two derivatives at fixed spatial point. -/
structure Windowed where
  a : ℝ → Plane → ℂ
  b : ℝ → Plane → ℂ
  c : ℝ → Plane → ℂ
  ha : Continuous (Function.uncurry a)
  hb : Continuous (Function.uncurry b)
  hc : Continuous (Function.uncurry c)
  da : ∀ t x, HasDerivAt (fun s => a s x) (b t x) t
  db : ∀ t x, HasDerivAt (fun s => b s x) (c t x) t
  local_support : ∀ t : ℝ, ∃ K : Set Plane, IsCompact K ∧
    ∀ s ∈ Icc (t-1) (t+1), ∀ x ∉ K, a s x = 0 ∧ b s x = 0 ∧ c s x = 0

namespace Windowed
variable (w : Windowed) (d : Data)

def pos (s : ℝ) (x : Plane) := w.a s x * d.field s x

def vel (s : ℝ) (x : Plane) := w.b s x * d.field s x + w.a s x * d.dt.field s x

def acc (s : ℝ) (x : Plane) :=
  w.c s x * d.field s x + 2 * w.b s x * d.dt.field s x +
    w.a s x * d.dt.dt.field s x

theorem derivatives {u v a : ℝ → Ambient}
    (hu : ∀ s, ∀ᵐ x ∂volume, u s x = w.pos d s x)
    (hv : ∀ s, ∀ᵐ x ∂volume, v s x = w.vel d s x)
    (ha : ∀ s, ∀ᵐ x ∂volume, a s x = w.acc d s x) (t : ℝ) :
    HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t := by
  obtain ⟨K,hK,hS⟩ := w.local_support t
  constructor
  · apply compact_derivative hu hv _ _ hK
    · intro s hs x hx
      obtain ⟨h₁,h₂,_⟩ := hS s hs x hx
      simp [vel,h₁,h₂]
    · exact fun s x => (w.da s x).mul (d.time x s)
    · exact (w.hb.mul d.joint).add (w.ha.mul d.dt.joint)
  apply compact_derivative hv ha _ _ hK
  · intro s hs x hx
    obtain ⟨h₁,h₂,h₃⟩ := hS s hs x hx
    simp [acc,h₁,h₂,h₃]
  · intro s x
    convert! ((w.db s x).mul (d.time x s)).add
      ((w.da s x).mul (d.dt.time x s)) using 1
    unfold acc
    ring
  · exact ((w.hc.mul d.joint).add
      ((continuous_const.mul w.hb).mul d.dt.joint)).add (w.ha.mul d.dt.dt.joint)
end Windowed

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving


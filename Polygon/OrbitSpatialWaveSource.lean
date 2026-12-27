import Polygon.OrbitSpatialWaveProduct
import Polygon.OrbitSpatialWavePassDisk
import Polygon.OrbitHexWaveSommerfeldMovingWindow

/-! # The source term of a windowed free wave in a moving chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

open OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {x : Plane} {l : ℝ} {i : Option (Fin n)}

namespace Windowed
variable (w : Windowed) (d : Data) {t ε : ℝ}

def source (s : ℝ) (p : Plane) :=
  (w.c s p - lapC (w.a s) p) * d.field s p + 2 * w.b s p * d.dt.field s p -
    2 * crossTerm (w.a s) (d.field s) p

theorem source_eq (ha : ContDiff ℝ ∞ (w.a t)) (p : Plane) :
    w.acc d t p - w.source d t p = lapC (w.pos d t) p := by
  change _ = lapC (w.a t * d.field t) p
  rw [lapC_mul ha (d.smooth t)]
  simp only [acc,source,Pi.add_apply,Pi.mul_apply,Pi.ofNat_apply,d.lap_eq]
  ring

theorem disk_jet {U V u v a : ℝ → Ambient} {g : Ambient}
    (hi : diskChart z K x l i) (ha : ContDiff ℝ ∞ (w.a t))
    (hc : HasCompactSupport (w.a t)) (hs : Function.support (w.a t) ⊆ ball x l)
    (hu : ∀ s, ∀ᵐ p ∂volume, u s p = w.pos d s p)
    (hv : ∀ s, ∀ᵐ p ∂volume, v s p = w.vel d s p)
    (haa : ∀ s, ∀ᵐ p ∂volume, a s p = w.acc d s p)
    (hg : ∀ᵐ p ∂volume, g p = w.source d t p) (he : ‖g‖ ≤ ε)
    (hl : ∀ᶠ s in 𝓝 t, U s = fold (room K) z i (u s) ∧ V s = fold (room K) z i (v s)) :
    DiskJet z K U V t ε := by
  obtain ⟨h₁,h₂⟩ := w.derivatives d hu hv haa t
  refine ⟨x,l,i,w.pos d t,u,v,a t-g,g,hi,ha.mul (d.smooth t),hc.mul_right,?_,hu t,?_,
    h₁,by rw [add_sub_cancel]; exact h₂,he,hl⟩
  · intro p hp
    exact hs (fun he' => hp (show w.pos d t p = 0 by rw [pos,he',zero_mul]))
  · filter_upwards [Lp.coeFn_sub (a t) g,haa t,hg] with p hp ha' hg'
    rw [hp,Pi.sub_apply,ha',hg',source_eq w d ha]

end Windowed
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

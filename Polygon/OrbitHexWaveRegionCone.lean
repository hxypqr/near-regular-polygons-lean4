import Polygon.OrbitHexWaveRegionRigid
import Polygon.OrbitHexWaveRegionWindow

/-! Transfer to a single, canonical family of unbounded cone models
indexed only by the turning angle, independent of side lengths,
location and orientation of the moving polygon. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail Transfer Tangential CornerRate
open Tail.Fan OrbitMark OrbitFactor

lemma inside_cone {α : ℝ} (ha : α ∈ Ioo 0 π) : (interior (Sector.cone α)).Nonempty := by
  rw [(Sector.cone_open α).interior_eq]
  exact ⟨Sector.point ((π-α)/2) 1, Sector.point_mem ha
    ⟨by linarith [ha.2],by linarith [ha.2]⟩ zero_lt_one⟩

open scoped Classical in
def cone (α : ℝ) : Region :=
  if ha : α ∈ Ioo 0 π then
    ⟨closure (Sector.cone α),isClosed_closure,(Sector.cone_convex α).closure,
      (inside_cone ha).mono (interior_mono subset_closure)⟩
  else free

lemma cone_kernel {α : ℝ} (ha : α ∈ Ioo 0 π) (a : ℝ) (x y : Plane) :
    (cone α).kernel a x y = Sector.kernel α a x y := by
  have hi : interior (cone α).pts = Sector.cone α := by
    rw [cone,dif_pos ha]
    exact ((Sector.cone_convex α).interior_closure_eq_interior_of_nonempty_interior
      (inside_cone ha)).trans (Sector.cone_open α).interior_eq
  have he : (cone α).bridges a x y = Sector.stays α a x y := by
    ext p
    simp only [bridges,hi,Sector.stays,Sector.walk]
  rw [kernel,he]
  rfl

def axes (a : ℝ) (z : Plane) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.addRight (-z)).trans
    (LinearIsometryEquiv.ofSurjective (frame a)
      (LinearMap.surjective_of_injective (f:=(frame a).toLinearMap)
        (frame a).injective)).toIsometryEquiv

def chart (p : space 6) (i : Fin 6) : Plane ≃ᵢ Plane :=
  axes (theta p i) (displaced p (i+1))

lemma chart_apply (p : space 6) (i : Fin 6) (x : Plane) :
    chart p i x = identify p i x := by
  unfold identify polarFrame
  rw [sub_eq_add_neg]
  rfl

variable {p : space 6} {K : Body} (N : Tail.Fan.NormalData K p)
    {m : FilterMask} {c : Plane} {r δ : ℝ}

include N in
theorem wave_cone (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r) (v : Ambient) (t : ℝ) :
    (sector (displaced p) i).wave m t v =
      pull (chart p i) ((cone (delta p i)).wave (push (chart p i) m) t
        (pull (chart p i).symm v)) := by
  refine wave_rigid _ ?_ hm hr v t
  intro a x y
  rw [sector_kernel N,cone_kernel (N.order.gap i),chart_apply,chart_apply]

def coneWindow (p : space 6) (i : Fin 6) (m : FilterMask) {D : Cutoff}
    (hD : Away D) (h δ t : ℝ) : Operators Ambient :=
  (pull (chart p i)).comp
    (((cone (delta p i)).window (push (chart p i) m) hD h δ t).comp (pull (chart p i).symm))

include N in
theorem window_cone (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r)
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    (sector (displaced p) i).window m hD h δ t = coneWindow p i m hD h δ t := by
  apply ContinuousLinearMap.ext
  intro v
  exact window_map hm (push_in (chart p i) hm) hr _ (wave_cone N i hm hr v) hd hD h t

end Polygon.Hexagon.Packet.Spectral.Region

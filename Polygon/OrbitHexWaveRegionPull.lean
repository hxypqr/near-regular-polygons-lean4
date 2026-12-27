import Polygon.OrbitHexWaveRegionResponse

/-! Ambient L² pullbacks by arbitrary rigid motions and truncation
of masks to an open region. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail

lemma preserving (e : Plane ≃ᵢ Plane) : MeasurePreserving e volume volume := by
  have h := (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  rw [show ((· + e 0) ∘ e.toRealLinearIsometryEquiv) = (e : Plane → Plane) by
    funext x; simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]] at h
  exact h

def pull (e : Plane ≃ᵢ Plane) : Operators Ambient :=
  (Lp.compMeasurePreservingₗᵢ ℂ e (preserving e)).toContinuousLinearMap

lemma pull_ae (e : Plane ≃ᵢ Plane) (v : Ambient) :
    ∀ᵐ x ∂volume, pull e v x = v (e x) := Lp.coeFn_compMeasurePreserving v (preserving e)

lemma norm_pull (e : Plane ≃ᵢ Plane) (v : Ambient) :
    ‖pull e v‖ = ‖v‖ := Lp.norm_compMeasurePreserving v (preserving e)

lemma pull_inverse (e : Plane ≃ᵢ Plane) (v : Ambient) :
    pull e.symm (pull e v) = v := by
  apply Lp.ext
  filter_upwards [pull_ae e.symm (pull e v),(preserving e.symm).quasiMeasurePreserving.ae
    (pull_ae e v)] with x hx hy
  rw [hx,hy,e.apply_symm_apply]

def trim (S : Region) (m : FilterMask) : FilterMask where
  f := (interior S.pts).indicator m.f
  measurable := m.measurable.indicator isOpen_interior.measurableSet
  bounded := by
    filter_upwards [m.bounded] with x hx
    by_cases h : x ∈ interior S.pts
    · rwa [indicator_of_mem h]
    rw [indicator_of_notMem h,norm_zero]
    exact zero_le_one

lemma trim_in (S : Region) {m : FilterMask} {c : Plane} {r : ℝ} (hm : m.InBall c r) :
    (S.trim m).InBall c r := by
  filter_upwards [hm] with x hx h
  change (interior S.pts).indicator m.f x = 0
  by_cases hy : x ∈ interior S.pts
  · rw [indicator_of_mem hy,hx h]
  exact indicator_of_notMem hy _

def oddPart (S : Region) (e : Plane ≃ᵢ Plane) : Operators Ambient :=
  (Charts.mask (interior S.pts) isOpen_interior.measurableSet).multiplier.comp (1 - pull e)

lemma oddPart_ae (S : Region) (e : Plane ≃ᵢ Plane) (v : Ambient) :
    ∀ᵐ x ∂volume, S.oddPart e v x =
      (interior S.pts).indicator (fun x => v x - v (e x)) x := by
  let m := Charts.mask (interior S.pts) isOpen_interior.measurableSet
  filter_upwards [m.clip_ae (v - pull e v),Lp.coeFn_sub v (pull e v),pull_ae e v]
    with x hx hy hz
  change m.clip (v - pull e v) x = _
  rw [hx,hy,Pi.sub_apply,hz]
  change (interior S.pts).indicator (fun _ => (1:ℂ)) x * (v x - v (e x)) = _
  by_cases h : x ∈ interior S.pts
  · rw [indicator_of_mem h,indicator_of_mem h,one_mul]
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]

end Polygon.Hexagon.Packet.Spectral.Region

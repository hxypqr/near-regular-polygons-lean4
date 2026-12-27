import Polygon.OrbitRouteWallStrict
import Polygon.OrbitRouteWallSigned

/-! # The smooth odd amplitude in a neighborhood of both physical walls -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology Set Metric CornerRate Hexagon.Packet
open scoped ContDiff
variable {T d h p : ℝ} {U : Set Rays} {W : Slab} {X : Rays}

def carrier (W : Slab) (h p t : ℝ) (x : Rays) :=
  (phase (p/h*(x.2.1+x.2.2-t)))⁻¹ * W.lagged x h p t

theorem StrictBand.carrier_smooth (H : StrictBand T d U) (hw : T-d < W.lo)
    (hx : X ∈ U) (hp : p/h ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (W.carrier h p t) X := by
  obtain ⟨V,hv,hV⟩ := H.thicken hw hx
  obtain ⟨A,R,_,ha,hr,he⟩ := hV.spatial_lagged (W:=W) (by linarith) hV.compact
    (mapsTo_id V) (fun _ _ => contDiffAt_id)
  have hg : W.carrier h p t =ᶠ[𝓝 X] fun z =>
      A 0 z + (Complex.I / ((p/h:ℝ):ℂ)) * R 0 (p/h) z := by
    filter_upwards [hv] with y hy
    have hh := he 0 y hy h p t hp
    simp only [id_eq,Slab.symbol,zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
      one_mul,pow_one] at hh
    rw [carrier,hh,inv_mul_cancel_left₀ (show phase (p/h*(y.2.1+y.2.2-t)) ≠ 0 from
      Complex.exp_ne_zero _)]
  exact ((ha 0 X (mem_of_mem_nhds hv)).add (contDiffAt_const.mul
    ((hr 0).smooth (p/h) X (mem_of_mem_nhds hv)))).congr_of_eventuallyEq hg

end Polygon.Transfer.NormalForm.Cone.Slab

namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real CornerRate Set OrbitMark Tail.Fan Cone Slab
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {i : Fin n} {x y : Plane}
    {T d h p : ℝ} {W : Slab} {V : Bool → Set Rays}

def amp (W : Slab) (z : space n) (i : Fin n) (e f : Bool) (h p t : ℝ) (u : Plane × Plane) :=
  (phase (p/h*(cornerTime z i u.1 u.2-t)))⁻¹ * full W z i e f u.1 u.2 h p t

lemma amp_eq (W : Slab) (z : space n) (i : Fin n) (e f : Bool) (h p t : ℝ) :
    amp W z i e f h p t =
      (W.carrier h p t ∘ Function.uncurry (sheet z i e f false)) -
      (W.carrier h p t ∘ Function.uncurry (sheet z i e f true)) := by
  funext u
  simp only [amp,full,pair,response,Pi.sub_apply,Function.comp_apply,Function.uncurry,
    carrier,sheet,signedAngle,Bool.false_eq_true,if_false,if_true,cornerTime,point_lens,mul_sub]

lemma amp_left (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (h p t : ℝ) (x y : Plane) :
    amp W z i e f h p t (mirror z i e x,y) = -amp W z i e f h p t (x,y) := by
  simp only [amp,full_left G,cornerTime,←point_lens,mirror_norm G,mul_neg]

lemma amp_right (G : Tail.Fan.NormalData K z) (i : Fin n) (W : Slab)
    (e f : Bool) (h p t : ℝ) (x y : Plane) :
    amp W z i e f h p t (x,mirror z i f y) = -amp W z i e f h p t (x,y) := by
  simp only [amp,full_right G,cornerTime,←point_lens,mirror_norm G,mul_neg]

theorem amp_smooth (G : Tail.Fan.NormalData K z)
    (hx : x ∈ K.pts) (hy : y ∈ K.pts)
    (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (hv : ∀ b, readings i x y z b ∈ V b)
    (hp : p/h ≠ 0) (t : ℝ) (e f : Bool) :
    ContDiffAt ℝ ∞ (amp W z i e f h p t) (x,y) := by
  obtain ⟨_,hr,hs⟩ := (H false).valid _ (hv false)
  have hx' : centerFrame z i x ≠ 0 := norm_pos_iff.mp hr
  have hy' : centerFrame z i y ≠ 0 := norm_pos_iff.mp hs
  have hh (b : Bool) : ContDiffAt ℝ ∞
      (W.carrier h p t ∘ Function.uncurry (sheet z i e f b)) (x,y) := by
    refine ((H b).carrier_smooth hw ?_ hp t).comp (x,y)
      (sheet_smooth (regular_point G _ hx hx').1 (regular_point G _ hy hy').1 b)
    change sheet z i e f b x y ∈ V b
    rw [sheet_eq G hx hy hx' hy']
    exact hv b
  rw [amp_eq]
  exact (hh false).sub (hh true)

end Polygon.Transfer.NormalForm.Sectors.Wall

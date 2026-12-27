import Polygon.OrbitHexWaveSommerfeldMaskScale
import Polygon.OrbitRouteBearingWall
import Polygon.OrbitWordParamConeDirectDistance

/-! The zero-reflection geometric ray bounds the distance between
the two supports. The rejected angular packet therefore has a uniform
interior ball in the original body at every nonzero point. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open Shear.Billiard Shear.Billiard.Angular Metric
open scoped ContDiff
variable {z : space N} {K : Body} {a B h : ℝ} {u : FilterMask}

private lemma inside_layout (V : Y.A.Valid K (displaced z) P.radius) (j : Fin Y.A.count) :
    Y.A.supports j ⊆ closedBall (Y.A.c j) P.radius := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall]
  by_contra! h
  have he : {y | ¬ (P.radius < dist y (Y.A.c j) → (Y.A.m j).f y = 0)} ∈ 𝓝 x := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds h),(Y.fine.smooth.smooth j).continuous.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds
          (show (Y.A.m j).f x ∈ ({0}:Set ℂ)ᶜ from hx))] with y hy hz
    exact fun ht => hz (ht hy)
  exact (Measure.measure_pos_of_mem_nhds volume he).ne' (ae_iff.mp (V.1 j))

private lemma ray_zero {δ : ℝ} (hd : δ ∈ Ioo (0:ℝ) π) {x y : Plane}
    (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ) :
    visible (physicalRays δ x y false) 0 := by
  have ha := (Sector.azimuth_data hd hx).2.1
  have hb := (Sector.azimuth_data hd hy).2.1
  simp only [visible,angleAt,physicalRays,signedAngle,Bool.false_eq_true,if_false,
    Int.cast_zero,mul_zero,zero_mul,add_zero,abs_lt]
  constructor <;> linarith [hd.1,ha.1,ha.2,hb.1,hb.2]

theorem Shielded.short_ray (H : Y.Shielded Z S w i) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
    ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
    ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
      dist x y < (Y.slotApertures Z S i).lo := by
  obtain ⟨d,V,hl,hV,hv⟩ := H
  obtain ⟨_,himg⟩ := (hV false).images
  filter_upwards [hv] with z hz
  intro K G x hx hx' y hy hy'
  let e := Y.A.edge (w i)
  have ha := (in_sector G e x).mp (interior_mono (body_sector G e) hx')
  have hb := (in_sector G e y).mp (interior_mono (body_sector G e) hy')
  have hh := ray_zero (G.gap e) ha hb
  rw [← center_dist z e]
  exact (direct_distance (G.gap e) ha hb 0 false hh).trans_lt
    ((himg _ (hz x hx y hy false) 0 hh).2.trans_lt hl)

theorem Shielded.clearance (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ z in 𝓝 (0:space N),
    ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
    ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
    ∀ p ∈ ({x,y} : Set Plane), ∀ B a : ℝ, 0 ≤ B → a ∈ Ioc (0:ℝ) 1 →
    Outside z (Y.A.edge (w i)) B a p → ball p (t*a/8) ⊆ interior K.pts := by
  obtain ⟨r,R,hr,he⟩ := H.annular
  let W := Y.slotApertures Z S i
  have hw : W.hi < 2*P.radius := (Y.slot_confined hz (S.label i)).short
  let t := min r (2*P.radius-W.hi)
  have ht : 0 < t := lt_min hr (sub_pos.mpr hw)
  refine ⟨t,ht,?_⟩
  filter_upwards [H.short_ray,he] with z hs hv
  intro K G T V x hx hx' y hy hy' p hp B a hB ha ho
  obtain ⟨Q,hQ,hg⟩ := V.2.2 (w i)
  have hd : dist x y ≤ W.hi := (hs G x hx hx' y hy hy').le.trans W.ordered
  have he' := (hv x hx y hy p hp).1
  have hyc := mem_closedBall.mp (inside_layout V (w i) hy)
  have ht' : t ≤ 2*P.radius-W.hi := min_le_right ..
  have hta := mul_le_of_le_one_right ht.le ha.2
  refine ho.interior_ball T hB ha hQ hg ?_ ht ((min_le_left _ _).trans he') ?_
  · rcases hp with rfl|rfl
    · exact interior_subset hx'
    exact interior_subset hy'
  have hxc := dist_triangle x y (Y.A.c (w i))
  rcases hp with rfl|rfl
  · linarith
  linarith [W.pos,W.ordered]

end Polygon.Transfer.NormalForm.Sectors.Mesh


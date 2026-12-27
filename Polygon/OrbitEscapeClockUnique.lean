import Polygon.OrbitEscapeClockBearing

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
variable {L : Beam n} {a b : Beam.Image}

lemma bearings_differ {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 r) (j k : ℤ) :
    θ - 2*j*r ≠ -θ - 2*k*r := by
  intro h
  rcases le_or_gt j k with hj|hj
  · have hh : (j : ℝ) ≤ k := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right hh hr.le,hθ.1]
  have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right hh hr.le,hθ.2]

lemma bearing_inj {r θ : ℝ} (hr : 0 < r) (hs : θ ∈ Ioo 0 r ∨ a.1 = b.1)
    (he : bearing r θ a = bearing r θ b) : a = b := by
  obtain ⟨e,j⟩ := a
  obtain ⟨f,k⟩ := b
  have ef : e = f := by
    rcases hs with ht|hef
    · cases e <;> cases f <;> first | rfl | skip
      · exact (bearings_differ hr ht j k he).elim
      · exact (bearings_differ hr ht k j he.symm).elim
    exact hef
  subst f
  simp only [bearing,sub_right_inj,mul_left_inj' hr.ne',mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
    Int.cast_inj] at he
  rw [he]

theorem endpoint_inj (H : Endpoints R L) (ha : a ∈ L.images) (hb : b ∈ L.images)
    (hs : L.stop ∈ interior R.pts ∨ a.1 = b.1) (he : endpoint L a = endpoint L b) : a = b := by
  obtain ⟨ha₀,ha₁⟩ := develop H ha
  obtain ⟨hb₀,hb₁⟩ := develop H hb
  rw [he,←hb₁] at ha₁
  apply bearing_inj (sub_pos.mpr (H.data.gap L.edge).2) _ (point_inj (norm_pos_iff.mpr H.ht) ha₀ hb₀ ha₁)
  refine hs.imp_left fun h => ?_
  exact (Sector.azimuth_data (H.data.gap L.edge)
    ((in_sector H.data L.edge _).mp (interior_mono (body_sector H.data L.edge) h))).2.1

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold

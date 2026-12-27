import Polygon.OrbitWordParamConeJetError

/-! # Smooth physical angular readings of two interior sector points -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

open CornerRate.Sector
variable {δ : ℝ} {x y : Plane}

lemma azimuth_smooth (hd : δ ∈ Ioo (0:ℝ) π) (hx : x ∈ Sector.cone δ) :
    ContDiffAt ℝ ∞ azimuth x := by
  obtain ⟨hr,hθ,_⟩ := azimuth_data hd hx
  have hlo : -(x 1)/‖x‖ ≠ -1 :=
    (arccos_lt_pi.mp (hθ.2.trans_le (sub_le_self _ hd.1.le))).ne'
  have hhi : -(x 1)/‖x‖ ≠ 1 := fun h =>
    hθ.1.ne' (arccos_eq_zero.mpr h.ge)
  have he : ContDiffAt ℝ ∞ (fun y : Plane => y 1) x :=
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  exact (contDiffAt_arccos hlo hhi).comp x
    (he.neg.div (contDiffAt_id.norm ℝ (norm_pos_iff.mp hr)) hr.ne')

/-- Physical data consist of the exterior angle and the two sector points,
in the same frame as the exact retarded kernel. -/
abbrev Scene := ℝ × Plane × Plane

def reads (b : Bool) (z : Scene) := physicalRays z.1 z.2.1 z.2.2 b

def Inside (z : Scene) := z.1 ∈ Ioo (0:ℝ) π ∧ z.2.1 ∈ Sector.cone z.1 ∧ z.2.2 ∈ Sector.cone z.1

lemma reads_smooth (b : Bool) {z : Scene} (hz : Inside z) :
    ContDiffAt ℝ ∞ (reads b) z := by
  obtain ⟨hd,hx,hy⟩ := hz
  have h₁ : ContDiffAt ℝ ∞ (fun q : Scene => azimuth q.2.1) z :=
    (azimuth_smooth hd hx).comp z (f:=fun q : Scene => q.2.1) contDiffAt_snd.fst
  have h₂ : ContDiffAt ℝ ∞ (fun q : Scene => azimuth q.2.2) z :=
    (azimuth_smooth hd hy).comp z (f:=fun q : Scene => q.2.2) contDiffAt_snd.snd
  have hg : ContDiffAt ℝ ∞ (fun q : Scene => signedAngle (azimuth q.2.1) (azimuth q.2.2) b) z :=
    by cases b; exact h₁.sub h₂; exact h₁.add h₂
  exact ((contDiffAt_const.sub contDiffAt_fst).prodMk hg).prodMk
    ((contDiffAt_snd.fst.norm ℝ (norm_pos_iff.mp (azimuth_data hd hx).1)).prodMk
      (contDiffAt_snd.snd.norm ℝ (norm_pos_iff.mp (azimuth_data hd hy).1)))

end Polygon.Transfer.NormalForm.Cone.Slab

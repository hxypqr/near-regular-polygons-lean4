import Polygon.OrbitMobileStationary

/-! # Unfolding a regular cut in a moving side chart

An incoming coordinate is used on a full disk. The outgoing evaluation
uses a moving Euclidean isometry fixing the reference base point.
The orthogonal transverse change costs precisely one sign. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan MeasureTheory Hexagon.Packet CornerRate
namespace CornerPlan


structure Join (G : CornerPlan e T X) where
  word : Fin (k+1) → List (Fin n)
  short : ∀ i, (word i).length ≤ 1
  ray : ∀ i (s : ℝ), Path.iso 0 (word i) (X i + s • G.entering i) = X i + s • G.leaving i

theorem Located.join (H : G.Located R) (hv : ¬G.Varies R)
    (hn : 3 ≤ n) (hR : Regular n R) : Nonempty G.Join := by
  choose a ha h using H.seam_align hv hn hR
  refine ⟨fun i => (a i).reverse,fun i => by simpa using ha i,?_⟩
  intro i t
  rw [Path.iso_reverse,← h i t]
  exact (Path.iso 0 (a i)).symm_apply_apply _

namespace Join
variable (J : G.Join)

def flat (H : G.Located R) (hv : ¬G.Varies R)
    (hi : ∀ i, X i ∈ interior R.pts) : G.Join where
  word _ := []
  short _ := by simp
  ray i s := by rw [H.align hv (hi i)];rfl

lemma fixed (i : Fin (k+1)) : Path.iso 0 (J.word i) (X i) = X i := by
  simpa using J.ray i 0

lemma transverse (H : G.Located R) (i : Fin (k+1)) :
    ∃ d : ℝ, d^2 = 1 ∧ ∀ s t : ℝ,
      Path.iso 0 (J.word i) (X i + (s • G.entering i + t • perpendicular (G.entering i))) =
      X i + (s • G.leaving i + (d*t) • perpendicular (G.leaving i)) := by
  let E := Path.iso 0 (J.word i)
  let L := E.toRealLinearIsometryEquiv
  have he : L (G.entering i) = G.leaving i := by
    have h := J.ray i 1
    rw [one_smul,one_smul,frame_add,J.fixed,add_right_inj] at h
    exact h
  have hv : ‖G.leaving i‖ = 1 := by rw [← he,L.norm_map,H.unit]
  have hw : ‖L (perpendicular (G.entering i))‖^2 = 1 := by
    rw [L.norm_map,perpendicular_norm,H.unit,one_pow]
  have ho : inner ℝ (G.leaving i) (L (perpendicular (G.entering i))) = 0 := by
    rw [← he,L.inner_map_map,perpendicular_orthogonal]
  obtain ⟨d,hd,hf⟩ := only_normal hv hw ho
  refine ⟨d,hd,fun s t => ?_⟩
  rw [frame_add,J.fixed,map_add,map_smul,map_smul]
  change X i + (s • L (G.entering i) + t • L (perpendicular (G.entering i))) = _
  rw [he,hf,smul_smul,mul_comm t]

def phaseAt (z : space n) (v : CycleSpace k) :=
  Beam.action (beams e T X) G.cutsᶜ z T G.image
    (fun i => Path.iso z (J.word (previous i)) (v.1 (previous i))) v.1 v.2

end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

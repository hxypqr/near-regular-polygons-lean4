import Polygon.OrbitSpatialExactTravel

/-! # Exact developed lengths at all samples of a mixed plan -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

open Longitudinal
abbrev Samples (k : ℕ) := Fin (k+1) → ℝ

def inFrame (G : CornerPlan e T X) (u z : Samples k) (i : Fin (k+1)) :=
  X i + (u i • G.entering i + z i • perpendicular (G.entering i))

def outFrame (G : CornerPlan e T X) (u z : Samples k) (i : Fin (k+1)) :=
  X i + (u i • G.leaving i + z i • perpendicular (G.leaving i))

def developedGap (G : CornerPlan e T X) (b s t a c : ℝ) (i : Fin (k+1)) :=
  let v := tip (e i+1)
  if i ∈ G.cuts then
    √((dist (X (previous i)) v - s)^2 + a^2) + √((dist (X i) v + t)^2 + c^2)
  else √((T i + t - s)^2 + (b*c-a)^2)

theorem Located.frame_link (H : G.Located R) (i : Fin (k+1)) :
    ∃ b : ℝ, b^2 = 1 ∧ ∀ u z : Samples k,
      Beam.pathLength (beams e T X) G.cutsᶜ 0 G.image i (G.outFrame u z (previous i))
        (G.inFrame u z i) = G.developedGap b (u (previous i)) (u i) (z (previous i)) (z i) i := by
  have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
  by_cases hi : i ∈ G.cuts
  · refine ⟨1,one_pow _,fun u z => ?_⟩
    simp only [Beam.pathLength,Finset.mem_compl,hi,not_true_eq_false,if_false,if_true,
      outFrame,inFrame,leaving,entering,after,before,hp,developedGap,cornerTime,beams]
    exact congrArg₂ (· + ·)
      (frame_outward _ _ (H.off (previous i) (e i+1)) _ _)
      (frame_inward _ _ (H.off i (e i+1)) _ _)
  let E := Path.iso 0 (developments e G.image i)
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  obtain ⟨b,hb,ht⟩ := frame_travel E (X (previous i)) (X i) hx.symm
  refine ⟨b,hb,fun u z => ?_⟩
  have he : dist (E (X i)) (X (previous i)) = T i := H.direct_time i hi
  specialize ht (u (previous i)) (u i) (z (previous i)) (z i)
  rw [he] at ht
  simp only [Beam.pathLength,Finset.mem_compl,hi,not_false_eq_true,if_true,if_false,
    outFrame,inFrame,leaving,entering,after,before,hp,developedGap,Path.iso_reverse]
  exact ht

theorem Located.unit (H : G.Located R) (i : Fin (k+1)) : ‖G.entering i‖ = 1 :=
  unit_norm (sub_ne_zero.mpr (H.ne_before i))

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

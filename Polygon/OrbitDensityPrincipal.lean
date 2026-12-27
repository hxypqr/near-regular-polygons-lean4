import Polygon.OrbitDensityWindow

/-! # The untruncated physical leading product on a stationary axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}

variable (c : Y.Center)

abbrev input (z : space N) (v : CycleSpace c.S.degree) (i : Fin (c.S.degree+1)) :=
  Path.iso z (c.join.word (previous i)) (v.1 (previous i))

def leading (Z : Slab) (v : CycleSpace c.S.degree) : ℂ :=
  (c.join.parity:ℂ) * ∏ i, Y.principalFactor Z c.S c.w c.J c.l 0 i
    (c.input 0 v i) (v.1 i) (v.2 i)

lemma principal_slot (hz : Confined Y.A P.radius (P.t+P.t) Z)
    {u : ℝ} (hu : c.A.Spaced (fun _ => u)) (ρ : ℝ)
    (i : Fin (c.S.degree+1)) :
    Y.principalFactor Z c.S c.w c.J c.l 0 i (c.A.leaveAt (fun _ => u) (previous i))
      (c.A.arriveAt (fun _ => u) i) ρ =
    c.A.physicalFront ρ i (c.A.leaveAt (fun _ => u) (previous i))
      (c.A.arriveAt (fun _ => u) i) := by
  have h := aperture_value hz c.S i
  by_cases hi : i ∈ c.A.cuts
  · have hn : i ∉ c.J := by simpa only [J,Finset.mem_compl,not_not] using hi
    have he := c.located.elapsed_tip hu hi
    simp only [Function.comp_apply] at he
    rw [principalFactor,if_neg hn,vertexLead,physicalFront,if_pos hi]
    dsimp only [Function.comp_apply]
    rw [he,h.2,mul_one]
  have he := c.located.elapsed_direct hu hi
  have hm : i ∈ c.J := Finset.mem_compl.mpr hi
  rw [principalFactor,if_pos hm,physicalFront,if_neg hi]
  change trail (Y.A.edge (c.w i)) 0 _ _ (c.l i).1 (c.l i).2 = _ at he
  dsimp only [Function.comp_apply]
  change _ = Beam.sign (c.l i) * outgoingFactor ρ *
    ↑((√(trail (Y.A.edge (c.w i)) 0 (c.A.leaveAt (fun _ => u) (previous i))
      (c.A.arriveAt (fun _ => u) i) (c.l i).1 (c.l i).2))⁻¹)
  rw [he,h.1,one_div,Complex.ofReal_inv,mul_assoc]

theorem leading_axis (hz : Confined Y.A P.radius (P.t+P.t) Z)
    {v : ℝ × ℝ} (hu : c.A.Spaced (fun _ => v.1)) :
    c.leading Z (c.F (axis c.S.degree v)) = c.join.product (c.F (axis c.S.degree v)) := by
  have he : c.F (axis c.S.degree v) = (c.A.arriveAt (fun _ => v.1),fun _ => v.2) := by
    simp only [F,Longitudinal.axis,Longitudinal.frame_apply,Pi.zero_apply,zero_smul,add_zero]
    rfl
  rw [he,leading,Join.product]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [input,arriveAt,c.join.ray]
  exact c.principal_slot hz hu _ i

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors

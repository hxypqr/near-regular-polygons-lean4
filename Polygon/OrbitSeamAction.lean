import Polygon.OrbitSeamFrame

/-! # Exact action in the incoming disks, with moving outgoing mirrors -/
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
theorem Located.independent_link (H : G.Located R) (i : Fin (k+1)) :
    ∃ b : ℝ, b^2 = 1 ∧ ∀ u z z' : Samples k,
      Beam.pathLength (beams e T X) G.cutsᶜ 0 G.image i (G.outFrame u z' (previous i))
        (G.inFrame u z i) = G.developedGap b (u (previous i)) (u i) (z' (previous i)) (z i) i := by
  have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
  by_cases hi : i ∈ G.cuts
  · refine ⟨1,one_pow _,fun u z z' => ?_⟩
    simp only [Beam.pathLength,Finset.mem_compl,hi,not_true_eq_false,if_false,if_true,
      outFrame,inFrame,leaving,entering,after,before,hp,developedGap,cornerTime,beams]
    exact congrArg₂ (· + ·)
      (frame_outward _ _ (H.off (previous i) (e i+1)) _ _)
      (frame_inward _ _ (H.off i (e i+1)) _ _)
  let E := Path.iso 0 (developments e G.image i)
  have hx := H.ne_after (previous i)
  rw [after,hp,if_neg hi] at hx
  obtain ⟨b,hb,ht⟩ := frame_travel E (X (previous i)) (X i) hx.symm
  refine ⟨b,hb,fun u z z' => ?_⟩
  have he : dist (E (X i)) (X (previous i)) = T i := H.direct_time i hi
  specialize ht (u (previous i)) (u i) (z' (previous i)) (z i)
  rw [he] at ht
  simp only [Beam.pathLength,Finset.mem_compl,hi,not_false_eq_true,if_true,if_false,
    outFrame,inFrame,leaving,entering,after,before,hp,developedGap,Path.iso_reverse]
  exact ht


namespace Join
variable (J : G.Join)
theorem frame_action (H : G.Located R) :
    ∃ b : Samples k, (∀ i, b i ^ 2 = 1) ∧ ∀ u p z : Samples k,
      J.phaseAt 0 (frame X G.entering H.unit ((u,p),z)) = G.developedAction b u p z := by
  choose b hb ht using H.independent_link
  choose d hd he using J.transverse H
  refine ⟨fun i => d (previous i) * b i,fun i => by rw [mul_pow,hd,hb,one_mul],fun u p z => ?_⟩
  let z' := fun i => d i * z i
  have hx (i) : Path.iso 0 (J.word i) (G.inFrame u z i) = G.outFrame u z' i :=
    he i (u i) (z i)
  change Beam.action (beams e T X) G.cutsᶜ 0 T G.image
    (fun i => Path.iso 0 (J.word (previous i)) (G.inFrame u z (previous i))) (G.inFrame u z) p = _
  unfold Beam.action developedAction
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hx,ht i u z z']
  have hs := hd (previous i)
  have h₁ : (z' (previous i))^2 = (z (previous i))^2 := by
    unfold z'
    rw [mul_pow,hs,one_mul]
  have h₂ : (b i * z i - z' (previous i))^2 =
      (d (previous i)*b i * z i - z (previous i))^2 := by
    unfold z'
    linear_combination ((z (previous i))^2 - (b i * z i)^2) * hs
  simp only [developedGap,h₁,h₂]
end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

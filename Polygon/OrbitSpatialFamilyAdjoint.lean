import Polygon.OrbitSpatialFamilyCoupled
import Polygon.OrbitSpatialWaveReturn

/-! # The reversed gated passage is the adjoint of the front product -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {C D : Cutoff}

lemma adjoint_gate (G : EvenFamily hn hR Y.A) (z : space N) (a : Fin Y.A.count) :
    adjoint (G.m z a).multiplier = (G.m z a).multiplier := by
  ext1 u
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(G.m z a).clip_ae u,(G.m z a).clip_ae v] with p hu hv
  obtain ⟨r,_,hr⟩ := G.values z a p
  change ⟪u p,(G.m z a).clip v p⟫_ℂ = ⟪(G.m z a).clip u p,v p⟫_ℂ
  rw [hv,hu,hr,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem adjoint_front (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (J : List (Fin (S.degree+1))) :
    adjoint ((J.map (CutOrder.front (fun i => G.m z (a i)) (Y.passes Z hc hd K h S))).prod) =
      Y.adjointCourse G Z hc hd K z h S a J := by
  rw [← CutOrder.return_prod,CutOrder.returnList,← List.map_reverse,List.map_map]
  simp only [Function.comp_def,CutOrder.front,CutOrder.return_mul,adjoint_gate G,adjointCourse]

end Polygon.Transfer.NormalForm.Sectors.Mesh

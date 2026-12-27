import Polygon.OrbitCylinderEarly

/-! # The unique physical trajectory for each chosen launch -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark Billiard Axis Real
variable {n a : ℕ} [NeZero n] {K : Body} {A : Piece n → Prop}

namespace Label
variable (L : Label n A)

def Starts (K : Body) (a : ℕ) (M : Leg n) :=
  Trajectory K M 0 ∧ M.start = (L.leg a).start ∧ M.length 0 = L.len a ∧
    bearing M = bearing (L.leg a)

theorem reflects (hn : 5 ≤ n) (ha : 0 < a) {M : Leg n}
    (hb : bearing M = bearing (L.leg a)) : M.word ≠ [] := by
  intro he
  have hs := L.small hn ha
  rcases direct_bearing hn he with h|h <;> linarith [hs.1,hs.2]

theorem actual (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K) (ha : 0 < a) :
    ∃! M, L.Starts K a M := by
  obtain ⟨M,ht,hl,hb⟩ := L.exists_launch H hn hK ha
  obtain ⟨g,hg,hf⟩ := carry_vertex M.start (L.leg a).start false
  let P := instanceLeg hn M g false
  have hc : Copy M P g false := instance_copy hn M g false
  have he := L.reflects hn ha hb
  have hw : P.word ≠ [] := by
    intro hh
    have hh' := hc.hits.symm
    rw [hh,List.length_nil,List.length_eq_zero_iff] at hh'
    exact he hh'
  have hr := regular (by omega) hK
  have hp := (Billiard.physical hr _ hw).mpr
    (((Billiard.physical hr _ he).mp ht).copy hn hK hc)
  have hstart : P.start = (L.leg a).start := hc.start.trans hg
  have hlen : P.length 0 = L.len a := (hc.length hn).trans hl
  have hbe : bearing P = bearing (L.leg a) := by
    have hs : bearing M ∈ Set.Ioo 0 (wedge n) := by
      rw [hb]
      exact (L.interior hn ha).1
    have hpos : 0 < M.length 0 := hl.symm ▸ (L.root hn a).1
    rw [bearing,hc.start,(hc.rays hn).1,if_neg (by decide : false ≠ true),
      if_neg (by decide : false ≠ true),launch_vector hn hK ht,
      relabel_angle hn _ hs hpos,hf]
    exact hb
  refine ⟨P,⟨hp,hstart,hlen,hbe⟩,?_⟩
  rintro N ⟨hN,hNs,hNl,hNb⟩
  have hs := hNs.trans hstart.symm
  have hl' : ‖outgoing N‖ = ‖outgoing P‖ := hNl.trans hlen.symm
  apply launch_unique hn hK hN hp hs (hNl.trans hlen.symm)
  have he' := hNb.trans hbe.symm
  unfold bearing at he'
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,he',hl',hs]

end Label
end Polygon.Transfer.Shear


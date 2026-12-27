import Polygon.OrbitCoincideFocus

/-! # Time-circle embeddings on the first free flight -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical Fin.CommRing
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

variable [Fact (0 < L)]


open Shear Shear.Billiard
variable {p q : Plane} {f V : ℝ → Plane}

lemma first_arc (h : Motion n R p q L 1 f V) : Arc (AddCircle.liftIoc L 0 f) := by
  obtain ⟨d,hd,ha⟩ := h.front
  let b := min d L
  have hb : 0 < b := lt_min hd h.pos
  let W := Ioo (0:ℝ) b
  let U := (fun t : ℝ => (t : AddCircle L)) '' W
  have ho : IsOpen U := QuotientAddGroup.isOpenMap_coe W isOpen_Ioo
  have hn : (↑(b/2) : AddCircle L) ∈ U := ⟨b/2,⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨_,U,ho.mem_nhds hn,?_⟩
  have he (x : ℝ) (hx : x ∈ W) :
      dist p (AddCircle.liftIoc L 0 f ↑x) = x := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx.2
    rw [AddCircle.liftIoc_zero_coe_apply ⟨hx.1,h₂.le⟩,(ha x ⟨hx.1.le,h₁⟩).1,mul_one]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  have : x = y := by rw [←he x hx,hxy,he y hy]
  rw [this]

open FamilyCurve (cycle span Follows)

variable [NeZero m] {σ : ℝ} {D : Circuit n m}

lemma path_arc (h₅ : 5 ≤ n) (hR : Regular n R) (h : Follows σ R D L f) :
    Arc (AddCircle.liftIoc L 0 f) := by
  have hn : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 5) h₅
  have hl := h.length
  obtain ⟨g,hg,rfl⟩ := h.route
  obtain ⟨V,hV⟩ := cycle_motion hn hR D g (fun i => along h₅ hR (hg i)) (m-1)
  have hm : 0 < m := NeZero.pos _
  have hml : span D m = L := by
    rw [← hl,totalLength,span]
    exact (Fin.sum_univ_eq_sum_range (fun i => (D.legs (i : Fin m)).length 0) m).symm.trans
      (Finset.sum_congr rfl (fun i _ => by simp))
  rw [Nat.sub_add_cancel hm,Fin.natCast_self,hml] at hV
  exact first_arc hV

lemma hex_arc (hR : Regular 6 R) {D : Circuit 6 3} (h : HexCurve.Follows R D L f) :
    Arc (AddCircle.liftIoc L 0 f) := by
  have hl := h.length
  obtain ⟨g,hg,rfl⟩ := h.route
  obtain ⟨V₀,h₀⟩ := hex_arm hR (hg 0)
  obtain ⟨V₁,h₁⟩ := hex_arm hR (hg 1)
  obtain ⟨V₂,h₂⟩ := hex_arm hR (hg 2)
  rw [show (D.legs 0).finish = (D.legs 1).start from D.joins 1] at h₀
  rw [show (D.legs 1).finish = (D.legs 2).start from D.joins 2] at h₁
  rw [show (D.legs 2).finish = (D.legs 0).start from D.joins 0] at h₂
  rw [totalLength,Fin.sum_univ_three] at hl
  have hi (j : Fin 6) : tip j ∉ interior R.pts := ((regular (by decide) hR).vertex_frontier j).2
  have hV := (h₀.join h₁ (hi _)).join h₂ (hi _)
  rw [hl] at hV
  exact first_arc hV

end Stage
end Polygon.Transfer.NormalForm.Sectors

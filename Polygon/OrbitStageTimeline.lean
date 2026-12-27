import Polygon.OrbitStagePatch

/-! # A supported observation registers the whole local time interval -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open Coherent.Moving Unfold
variable {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}
    {l : Fin (S.degree+1) → Beam.Image} {m₀ : Fin (S.degree+1) → Option (Fin n)}
    {X₀ : ℝ → Fin (S.degree+1) → Plane}

theorem timeline (hd : Extended ℓ ρ) (hs : Stable ℓ ρ) (hr : 0 < m)
    (hf : A.Fixed m) (hm : Sheet A m₀) (F : Mobile Y Z)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (hX : Moves P S X₀) (ht : t ∈ Icc 0 L)
    (hi : ∀ i, X₀ t i ∈ interior R.pts) (hF : F.gateProduct ℓ 0 (X₀ t) w ≠ 0) :
    ∃ a : ℝ, |a| ≤ A.d ∧ ∀ s ∈ Icc 0 L, (∀ i, X₀ s i ∈ interior R.pts) →
      ∀ b, |b| ≤ A.d → Wrap L t s (b-a) → X₀ s = Clock.sites A m₀ I b := by
  obtain ⟨V,hv,hV⟩ := hX t ht hi
  have ho (j) : ¬Y.nearTip ℓ (w j) ∧ X₀ t j ∈ interior R.pts ∧
      (Y.A.m (w j)).f (X₀ t j) ≠ 0 := by
    have hh : F.outside ℓ 0 (w j) (X₀ t j) ≠ 0 := fun h =>
      hF (Finset.prod_eq_zero (Finset.mem_univ j) h)
    refine ⟨fun h => hh (if_pos h),hi j,?_⟩
    have he : (F.G.m 0 (w j)).f (X₀ t j) ≠ 0 := fun h => hh (by simp [Mobile.outside,h])
    exact F.G.support.self_of_nhds (w j) (subset_tsupport _ he)

  obtain ⟨l',I',a,ha,he,hq⟩ := direction_at hs hr hf hm hz hη hε ho hv
  let W := walls hf hm.1
  obtain ⟨J,_,hJ⟩ := Clock.same W F I (Clock.transitive W I I' hm)
  refine ⟨a,ha,?_⟩
  intro s ht' hi' b hb hw
  have h₀ : |b-a| ≤ P.t := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,(sheet_of A hd.1).1,P.pos]
  exact (propagate I' hm ha hb he hq hi' (hV s ht' hi' _ h₀ hw)).trans (congrFun hJ b)

end Stage
end Polygon.Transfer.NormalForm.Sectors

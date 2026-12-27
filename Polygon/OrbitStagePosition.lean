import Polygon.OrbitStageTravel

/-! # Every supported physical observation lies on a reference axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Shear.Billiard.Angular
open scoped Fin.CommRing
variable {e : Fin (S.degree+1) → Fin n} {u : Fin (S.degree+1) → Letter}
    {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}

lemma Encoded.direct_iff (h₅ : 5 ≤ n) (hℓ : 0 < ℓ)
    (h : Encoded P ℓ S e u X) (i) :
    i ∈ directSet e (elapsed P S) X ↔ u i ≠ 0 := by
  refine ⟨fun ha hi => ?_,fun hi => (sampled_direct h₅ hℓ h i hi).1⟩
  have hh := h.2.1 i
  rw [Exact,if_pos hi] at hh
  exact (mem_directSet _ _ _ i).mp ha hh

theorem Stable.position (hd : Stable ℓ ρ) (hm : 0 < m) (hf : A.Fixed m)
    (h : Encoded P ℓ S (Y.A.edge ∘ w) u X) (hh : ∀ i, X i ∈ Y.A.supports (w i)) :
    ∃ t : ℝ, |t| ≤ A.d ∧ X = (hd.seed hm hf h hh).G.arriveAt (fun _ => t) := by
  have hc := hd.preserve (A:=A) h hh
  let I := hd.seed hm hf h hh
  have hs : Comparison.Same I.G X := by
    intro i
    have hh := h.2.1 i
    have hu : i ∈ I.G.cuts ↔ u i = 0 := by
      rw [Mesh.Seed.G,CornerPlan.plan,Finset.mem_compl,hc.direct_iff A.high A.pos,not_not]
    by_cases hi : u i = 0
    · rw [if_pos (hu.mpr hi)]
      rwa [Exact,if_pos hi] at hh
    rw [if_neg (mt hu.mp hi)]
    rw [Exact,if_neg hi,target,if_neg hi] at hh
    exact hh.2
  obtain ⟨t,ht,he⟩ := Comparison.shift I.located I.aligned I.corner hs
  exact ⟨t,(he 0).symm.le.trans (mem_closedBall.mp (A.support 0 (hh 0))),ht⟩

theorem Stable.observation (hd : Stable ℓ ρ) (hm : 0 < m) (hf : A.Fixed m)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (ho : ∀ i, ¬Y.nearTip ℓ (w i) ∧ X i ∈ interior R.pts ∧ (Y.A.m (w i)).f (X i) ≠ 0)
    (hk : Kinematic P S X) :
    ∃ l, ∃ I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l,
      ∃ t : ℝ, |t| ≤ A.d ∧ X = I.G.arriveAt (fun _ => t) := by
  have ha (i) : X i ∈ Y.A.supports (w i) := subset_tsupport _ (ho i).2.2
  obtain ⟨v,hv⟩ := hk
  have hu (i) := read_segment hz A.short hη (ha i) (ho _).2.1 (ho i).2.1 (hv i)
  unfold Read at hu
  choose u he hb using hu
  have h : Encoded P ℓ S (Y.A.edge ∘ w) u X := by
    refine ⟨?_,he,?_⟩
    · intro i
      refine ⟨?_,fun j => (Y.far_support hε (ho i).1 (ha i) j).le⟩
      rw [regular_zero _ hR]
      exact interior_subset (ho i).2.1
    intro i
    obtain ⟨_,a,_,ha,_,h₁⟩ := hb i
    obtain ⟨b,_,hb,_,h₂,_⟩ := hb (i+1)
    rw [previous_sub,add_sub_cancel_right] at h₂
    exact aligned ha hb h₁ h₂
  exact ⟨_,hd.seed hm hf h ha,hd.position hm hf h ha⟩

end Stage
end Polygon.Transfer.NormalForm.Sectors

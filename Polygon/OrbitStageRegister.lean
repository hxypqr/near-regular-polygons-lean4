import Polygon.OrbitStagePosition
import Polygon.OrbitEscapeClockTotal

/-! # The unique axis coordinate of a sampled observation -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

open CornerCutoff



namespace Clock

lemma sites_injective (hf : A.Fixed r) (hm : Sheet A m)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l) : Function.Injective (sites A m I) := by
  obtain ⟨j,hj⟩ := I.corner
  have h₁ := ((walls hf hm.1).clear j (Finset.mem_compl.mp hj)).2
  have h₂ : ‖I.G.entering j‖ = 1 := Angular.unit_norm (sub_ne_zero.mpr (I.located.ne_before j))
  have h₃ := norm_ne_zero_iff.mp (h₂.trans_ne one_ne_zero)
  intro s t he
  have hx := congrFun he j
  simp only [sites,h₁,foldSite,arriveAt,add_right_inj] at hx
  exact smul_left_injective ℝ h₃ hx

lemma supported (hd : Stage.Stable ℓ ρ) (hr : 0 < r) (hf : A.Fixed r) (hm : Sheet A m)
    (F : Mobile Y Z) (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (ho : ∀ i, ¬Y.nearTip ℓ (w i) ∧ X i ∈ interior R.pts ∧ (Y.A.m (w i)).f (X i) ≠ 0)
    (hk : Kinematic P S X) :
    ∃! t : ℝ, |t| ≤ A.d ∧ X = sites A m I t := by
  obtain ⟨l',I',t,ht,he⟩ := hd.observation hr hf hz hη hε ho hk
  let H := walls hf hm.1
  have h' : l' ∈ copies H l := transitive H I I' hm
  obtain ⟨J,_,hs⟩ := same H F I h'
  have hx : X = sites A m I t := by
    rw [←hs]
    funext j
    change X j = foldSite 0 (I'.G.arriveAt (fun _ => t) j) (m j)
    rw [←he]
    cases m j with
    | none => rfl
    | some i =>
      rw [foldSite,if_pos (((regular hn hR).inside _).mp
        (interior_subset (ho j).2.1) i)]
  exact ⟨t,⟨ht,hx⟩,fun s h => sites_injective hf hm I (h.2.symm.trans hx)⟩


lemma from_gate (hd : Stage.Stable ℓ ρ) (hr : 0 < r) (hf : A.Fixed r) (hm : Sheet A m)
    (F : Mobile Y Z) (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (ho : ∀ i, X i ∈ interior R.pts) (hk : Kinematic P S X)
    (hg : F.gateProduct ℓ 0 X w ≠ 0) :
    ∃! t : ℝ, |t| ≤ A.d ∧ X = sites A m I t := by
  refine supported hd hr hf hm F I hz hη hε ?_ hk
  intro j
  have hh : F.outside ℓ 0 (w j) (X j) ≠ 0 := fun h =>
    hg (Finset.prod_eq_zero (Finset.mem_univ j) h)
  refine ⟨fun h => hh (if_pos h),ho j,?_⟩
  have he : (F.G.m 0 (w j)).f (X j) ≠ 0 := fun h => hh (by simp [Mobile.outside,h])
  exact F.G.support.self_of_nhds (w j) (subset_tsupport _ he)

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold

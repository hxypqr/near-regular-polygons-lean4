import Polygon.OrbitStageSpot
import Polygon.OrbitAxisModels

/-! # Stationarity forces strictness on the retained mesh -/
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

namespace Spot
open Shear Shear.Axis
variable {ρ : Accuracy P} (A : Spot Y Z ℓ η ρ S w)

def Varying : Prop :=
  ∀ l, ∀ hl : l ∈ A.sheet, (CornerPlan.plan _ _ _ hl).Varies R

def Fixed (m : ℕ) : Prop :=
  ¬ A.Varying ∧ A.LegalAt ∧ A.freeᶜ.card = m ∧
    ∀ i, i ∉ A.free → A.center (previous i) ∈ interior R.pts ∧ A.center i ∈ interior R.pts

lemma Fixed.strict {A : Spot Y Z ℓ η ρ S w} (h : A.Fixed m) :
    ∀ i, i ∉ A.free → Y.Shielded Z S w i := fun i hi =>
  A.shielded i hi (h.2.1 i hi)

def Fixed.window {A : Spot Y Z ℓ η ρ S w} (h : A.Fixed m) : Mobile.WindowData Y Z S w :=
  A.window h.2.1

open Shear.Billiard CutOrder

lemma fixed_of_front [NeZero m] (ht : P.t + P.t < 3/8)
    {l : Fin (S.degree+1) → Beam.Image} (hh : l ∈ A.sheet)
    (hv : ¬ (CornerPlan.plan _ _ _ hh).Varies R)
    (hc : (CornerPlan.plan _ _ _ hh).cuts.card = m)
    {D : Circuit n m}
    (hf : ∀ i, StrictFront ((Y.A.edge ∘ w) (atSlot hc i))
      (A.center (previous (atSlot hc i))) (A.center (atSlot hc i))
      (alpha D.legs i) (betaRay D.legs i)) : A.Fixed m := by
  have H := (near_tables A.high hR).self_of_nhds
  have G := (Tail.Fan.normal_data hn hR).self_of_nhds
  rw [regular_zero _ hR] at H G
  refine ⟨fun h => hv (h l hh),?_,hc,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := enumerate hc (Finset.mem_compl.mpr hj)
    exact (hf i).legal
  intro j hj
  have ht' : elapsed P S j < 3/4 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  obtain ⟨i,rfl⟩ := enumerate hc (Finset.mem_compl.mpr hj)
  rw [← (CornerPlan.plan _ _ _ hh).corner _ (marked hc i),cornerTime] at ht'
  exact ⟨at_open_center H G ((le_add_of_nonneg_right dist_nonneg).trans_lt ht') (hf i).left,
    at_open_center H G ((le_add_of_nonneg_left dist_nonneg).trans_lt ht') (hf i).right⟩

theorem classified {h₅ : 5 ≤ n} [NeZero m]
    {B : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin k → Shear.Order n m (Fin m)} (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m) (hk : 0 < k) (hg : ∀ i, (O i).legal B.F) (hl : L = ∑ i, B.length i)
    (ht : P.t+P.t < 3/8)
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (ho : ¬ Y.Overfull Z S w m) :
    A.Varying ∨ A.Fixed m := by
  by_cases ha : A.Varying
  · exact .inl ha
  apply Or.inr
  unfold Varying at ha
  push Not at ha
  obtain ⟨l,hh,hv⟩ := ha
  let C := CornerPlan.plan _ _ _ hh
  have hd := A.located C
  have hs := (elapsed_sum (P:=P) S).trans hl
  have hc : C.cuts.card = m := by
    refine le_antisymm ?_ (C.count I hm (elapsed_pos S) hs hd hv)
    by_contra! he
    obtain ⟨D,hD,hc,hL⟩ := CornerPlan.excess I hm (elapsed_pos S) hs hd hv he
    obtain ⟨E,hE,hCard⟩ := Finset.exists_subset_card_eq (show m-3+4 ≤ D.card by omega)
    exact ho ⟨m-3,by omega,E,hCard,fun i hi => A.shielded i
      (Finset.mem_compl.mp (hc (hE hi))) (hL i (hE hi)),
      fun i hi h => (sparse_elapsed h₅ hd hv ht (hc (hE hi))).1 (hc (hE h)),hz⟩
  obtain ⟨_,a,_,_,_,_,hf⟩ := incident_fronts I hm hk hg hc hs hd hv
  exact A.fixed_of_front ht hh hv hc (D:=(Shear.Order.family O B h₅ hm hk hg).circuits a) hf

open Hexagon Hexagon.Physical

theorem hex {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}
    {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {ρ : Accuracy P} (A : Spot Y Z ℓ η ρ S w) (ht : P.t+P.t < 3/8) :
    A.Varying ∨ A.Fixed 3 := by
  by_cases ha : A.Varying
  · exact .inl ha
  apply Or.inr
  unfold Varying at ha
  push Not at ha
  obtain ⟨l,hh,hv⟩ := ha
  have hd := A.located (CornerPlan.plan _ _ _ hh)
  obtain ⟨hc,⟨f,hf,_⟩,_⟩ := hex_three (j:=j) hR (elapsed_pos S) (elapsed_sum S) hd hv
  obtain ⟨D,w,hm⟩ := hex_realization hR hd hv hc f hf
  exact A.fixed_of_front ht hh hv hc (D:=D) hm.angles

end Spot

end Stage
end Polygon.Transfer.NormalForm.Sectors

import Polygon.OrbitStageMoving
import Polygon.OrbitStageAdvance

/-! # Propagation of a synchronized sampled orbit on an entire disk -/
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


open Shear.Billiard.Angular Coherent.Moving Unfold
variable {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}
    {l : Fin (S.degree+1) → Beam.Image} {m₀ : Fin (S.degree+1) → Option (Fin n)}
    {V₀ X₀ : Fin (S.degree+1) → Plane}

theorem direction_at (hd : Stable ℓ ρ) (hr : 0 < m) (hf : A.Fixed m) (hm : Sheet A m₀)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (ho : ∀ i, ¬Y.nearTip ℓ (w i) ∧ X i ∈ interior R.pts ∧ (Y.A.m (w i)).f (X i) ≠ 0)
    (hv : Linked P S X V₀) :
    ∃ l, ∃ I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l, ∃ t : ℝ, |t| ≤ A.d ∧
      X = I.G.arriveAt (fun _ => t) ∧ ∀ i, unitDir (V₀ i) = I.G.entering i := by
  have ha (i) : X i ∈ Y.A.supports (w i) := subset_tsupport _ (ho i).2.2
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

  let I := hd.seed hr hf h ha
  obtain ⟨t,ht,he⟩ := hd.position hr hf h ha
  refine ⟨_,I,t,ht,he,?_⟩
  intro i
  obtain ⟨_,a,_,ha',_,h₁⟩ := hb i
  obtain ⟨z,hz,h₂⟩ := incoming I (hd.preserve (A:=A) h ha) hm ht he i
  exact aligned_velocity _ _ ha' hz (h₁.symm.trans h₂)
    (unit_norm (sub_ne_zero.mpr (I.located.ne_before i)))

lemma propagate (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l) (hm : Sheet A m₀)
    (ha : |a| ≤ A.d) (hb : |b| ≤ A.d)
    (he : X = I.G.arriveAt (fun _ => a)) (hv : ∀ i, unitDir (V₀ i) = I.G.entering i)
    (ho : ∀ i, X₀ i ∈ interior R.pts)
    (hs : ∀ i, Span n (X i) (X₀ i) (V₀ i) (b-a)) :
    X₀ = Clock.sites A m₀ I b := by
  have hd := (Y.positive.trans A.short.1).trans A.margin
  have ht : |b-a| ≤ 2*A.d := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  funext i
  have hchart := hm.2.self_of_nhds i
  rw [regular_zero hn hR] at hchart
  have hu : ‖I.G.entering i‖ = 1 := unit_norm (sub_ne_zero.mpr (I.located.ne_before i))
  have hx : dist (X i) (A.center i) ≤ A.d := by
    rw [he,arriveAt,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]
    exact ha
  have hz : X i + (b-a) • unitDir (V₀ i) = I.G.arriveAt (fun _ => b) i := by
    rw [he,hv,arriveAt,arriveAt,sub_smul]
    abel
  have hy : dist (X i + (b-a) • unitDir (V₀ i)) (A.center i) ≤ A.d := by
    rw [hz,arriveAt,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]
    exact hb
  rw [Clock.sites,←hz]
  rcases lt_trichotomy 0 (b-a) with he|he|he
  · obtain ⟨_,hs⟩ := (hs i).1 he
    exact advance hn hR hchart hd hx hy (ho i) hs (abs_le.mp ht).2
  · rw [he.symm,zero_smul,add_zero,(hs i).2.2 he.symm]
    exact (fold_body (regular hn hR) (interior_subset (ho i))).symm
  obtain ⟨_,hs⟩ := (hs i).2.1 he
  simpa only [neg_smul,sub_neg_eq_add] using
    retreat hn hR hchart hd hx (ho i) hs (by linarith [(abs_le.mp ht).1])

end Stage
end Polygon.Transfer.NormalForm.Sectors

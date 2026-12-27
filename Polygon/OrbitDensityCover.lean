import Polygon.OrbitDensityNear

/-! # Subordinate plateaux on the finite-scale joint support -/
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
open Mobile Metric

def RealGate (g : c.Gate) : Prop :=
  ∀ y, ((g 0 y).re:ℂ) = g 0 y

def Follows (g : c.Gate) : Prop :=
  ∀ y, g 0 y ≠ 0 → c.Touch y

theorem subordinate_plateau (U : c.Box) (g : c.Gate)
    (V : Y.SeriesBundle Z c.S c.w c.J) (ho : ∀ i hi, (V i hi).OpenTable)
    (hc : Away C) (hd : Away D)
    (hg : c.RealGate g) (hs : c.Follows g)
    (K : Set (CycleSpace c.S.degree)) (hk : IsCompact K)
    (hu : ∀ v ∈ K, ∀ᶠ y in 𝓝 v, c.Good U y)
    (ht : ∀ v ∈ K, c.Touch v.1)
    (hf : ∀ v ∈ K, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v),
      ContDiffAt ℝ ∞ (fun q : c.Field => g q.2.1 q.2.2.1) y)
    {O : Set c.Field} (hO : IsOpen O) (hK : ∀ v ∈ K, (0,0,v) ∈ O) :
    ∃ b : c.Field → ℝ, c.Subordinate U V C D g b ∧ HasCompactSupport b ∧ tsupport b ⊆ O ∧
      ∀ v ∈ K, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v), b y = 1 := by
  let e : CycleSpace c.S.degree → c.Field := fun v => (0,0,v)
  have he : Continuous e := by unfold e;fun_prop
  let A : Set c.Field := {q | c.Good U q.2.2 ∧
      ContDiffAt ℝ ∞ (fun p : c.Field => g p.2.1 p.2.2.1) q ∧
      ∀ k, ContDiffAt ℝ ∞ (Y.freeInterpolation c.S c.w c.J V c.l C D k) q}
  have ha : e '' K ⊆ interior A ∩ O := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, hK _ hv⟩
    have hv' := (hu v hv).self_of_nhds
    have hfree := free_open V hc hd 0 hv'.2.2.2.1 (hv'.sites (ht v hv) V) ho
    exact ((continuous_snd.snd.tendsto (e v)).eventually (hu v hv)).and
      ((hf v hv).and hfree)
  obtain ⟨b,hb,hb',hsub,hbK⟩ :=
    Planar.compact_plateau (hk.image he) (isOpen_interior.inter hO) ha
  have hreg : tsupport b ⊆ A := fun _ h => interior_subset (hsub h).1
  refine ⟨b,⟨hb,fun q hq => (hreg hq).2.1,fun q hq => (hreg hq).2.2,?_,?_,?_,?_,?_⟩,
    hb',fun _ h => (hsub h).2,fun v hv => hbK _ (mem_image_of_mem e hv)⟩
  · intro h z u hu
    have hm := (hreg hu).1.1
    exact (c.F.symm_apply_apply u) ▸ hm
  · intro v hv
    have hm := (hreg hv).1.2.1
    change c.A.Spaced (c.F.symm (c.F _)).1.1 at hm
    rw [MeasurableEquiv.symm_apply_apply] at hm
    exact hm
  · intro v hv
    exact (hreg hv).1.2.2.1
  · exact fun v _ => hs _
  · exact fun v _ => hg _

set_option maxHeartbeats 1500000 in
lemma good_scale (hr : c.Room (c.V,c.p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : space N, ∀ v ∈ closedBall (c.V,c.p) ε,
      ∀ᶠ y in 𝓝 v, c.Good (c.boxFor x) y := by
  have hh : interior {v | c.Good (c.boxFor 0) v} ∈ 𝓝 (c.V,c.p) :=
    interior_mem_nhds.mpr (c.good_near _ hr)
  obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨ε,hε,fun x v hv => ?_⟩
  have h : ∀ᶠ y in 𝓝 v, c.Good (c.boxFor 0) y := mem_interior_iff_mem_nhds.mp (hs hv)
  filter_upwards [h] with y hy
  unfold Good
  rw [boxFor_same c x 0]
  exact hy

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors

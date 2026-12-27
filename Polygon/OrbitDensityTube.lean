import Polygon.OrbitDensityCover

/-! # Uniform cutoff for an entire family of moving directions -/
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

lemma touch_closed : IsClosed {v : CycleSpace c.S.degree | c.Touch v.1} := by
  have hs : ∀ i, IsClosed {v : CycleSpace c.S.degree | v.1 i ∈ Y.A.supports (c.w i)} :=
    fun i => (show IsCompact (Y.A.supports (c.w i)) from
      Y.fine.smooth.support (c.w i)).isClosed.preimage ((continuous_apply i).comp continuous_fst)
  simp only [Touch,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (hs (previous i)).inter (hs i)

lemma tube {b : c.Field → ℝ} {K : Set (CycleSpace c.S.degree)}
    (hk : IsCompact K) (hb : ∀ v ∈ K, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v), b y = 1) :
    ∀ᶠ t in 𝓝 ((0:ℝ),(0:space N)), ∀ v ∈ K, b (t.1,t.2,v) = 1 := by
  let a : (ℝ × space N) × CycleSpace c.S.degree → c.Field :=
    fun t => (t.1.1,t.1.2,t.2)
  have ha : Continuous a := by unfold a;fun_prop
  let O := a ⁻¹' (interior {q | b q = 1})
  let t : ℝ × space N := (0,0)
  have h : ({t} : Set (ℝ × space N)) ×ˢ K ⊆ O := by
    rintro ⟨u,v⟩ ⟨(rfl : u = t),hv⟩
    exact mem_interior_iff_mem_nhds.mpr (hb v hv)
  obtain ⟨U,W,ho,_,hu,hw,hs⟩ :=
    generalized_tube_lemma isCompact_singleton hk (isOpen_interior.preimage ha) h
  filter_upwards [ho.mem_nhds (hu (mem_singleton t))] with y hy v hv
  change a (y,v) ∈ {q | b q = 1}
  exact interior_subset (hs (show (y,v) ∈ U ×ˢ W from ⟨hy,hw hv⟩))

lemma switch_box {c : Y.Center} {x : space N}
    {V : Y.SeriesBundle Z c.S c.w c.J} {g : c.Gate} {b : c.Field → ℝ}
    (A : c.Subordinate (c.boxFor x) V C D g b) (y : space N) :
    c.Subordinate (c.boxFor y) V C D g b := by
  refine ⟨A.smooth,A.local_gate,A.regular,?_,A.spacing,A.room,A.touch,A.real⟩
  intro h z u hu
  rw [boxFor_same c y x]
  exact A.box h z u hu

def patch (d : ℝ) : Set (CycleSpace c.S.degree) :=
  closedBall (c.V,c.p) d ∩ {v | c.Touch v.1}

set_option maxHeartbeats 1000000 in
theorem section_tube (hr : c.Room (c.V,c.p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ≤ ε, ∀ (g : c.Gate)
      (V : Y.SeriesBundle Z c.S c.w c.J), (∀ i hi, (V i hi).OpenTable) →
      Away C → Away D → c.RealGate g → c.Follows g →
      (∀ v ∈ c.patch d, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v),
        ContDiffAt ℝ ∞ (fun q : c.Field => g q.2.1 q.2.2.1) y) →
      ∃ b : c.Field → ℝ, (∀ x, c.Subordinate (c.boxFor x) V C D g b) ∧
        HasCompactSupport b ∧
        ∀ᶠ t in 𝓝 ((0:ℝ),(0:space N)), ∀ v ∈ c.patch d, b (t.1,t.2,v) = 1 := by
  obtain ⟨ε,hε,hu⟩ := c.good_scale hr
  refine ⟨ε,hε,?_⟩
  intro d hd g V ho hc hd' hg hs hf
  have hk : IsCompact (c.patch d) := (isCompact_closedBall _ _).inter_right c.touch_closed
  obtain ⟨b,A,hb,_,hp⟩ := c.subordinate_plateau (c.boxFor 0) g V ho hc hd' hg hs (c.patch d)
    hk (fun v hv => hu 0 v (closedBall_subset_closedBall hd hv.1)) (fun _ hv => hv.2) hf
    isOpen_univ (fun _ _ => mem_univ _)
  exact ⟨b,switch_box A,hb,c.tube hk hp⟩

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors

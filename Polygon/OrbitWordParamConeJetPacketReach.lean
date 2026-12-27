import Polygon.OrbitWordParamConeJetPacketActive
import Polygon.OrbitHexWaveSommerfeldMaskWall

/-! # Small packet disks meeting the physical support are annular wall charts -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


open Coherent Coherent.Moving Wall Tail SchwartzMap Shear.Billiard
variable {B : Set 𝓢(Plane,ℂ)} {b : ℝ}

variable {z : space N} {K : Body}

private lemma active_layout (V : Y.A.Valid K (displaced z) P.radius) (j : Fin Y.A.count) :
    Y.A.supports j ⊆ closedBall (Y.A.c j) P.radius := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall]
  by_contra! h
  have he : {y | ¬ (P.radius < dist y (Y.A.c j) → (Y.A.m j).f y = 0)} ∈ 𝓝 x := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds h),(Y.fine.smooth.smooth j).continuous.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds
          (show (Y.A.m j).f x ∈ ({0}:Set ℂ)ᶜ from hx))] with y hy hz
    exact fun ht => hz (ht hy)
  exact (Measure.measure_pos_of_mem_nhds volume he).ne' (ae_iff.mp (V.1 j))

theorem Shielded.reach (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) :
    ∃ a A α : ℝ, 0 < a ∧ 0 < α ∧ ∀ᶠ z in 𝓝 (0:space N),
    ∀ {K : Body}, Tail.Fan.NormalData K z → Arena z K →
    Y.A.Valid K (displaced z) P.radius →
    ∀ {r : ℝ}, r < α → ∀ {x : Plane} {l : Option (Fin N)}, diskChart z K x r l →
    ∀ u ∈ Y.A.supports (w (previous i)) ∩ interior K.pts,
    ∀ v ∈ Y.A.supports (w i) ∩ interior K.pts,
    ∀ p ∈ ({u,v} : Set Plane), dist p x < 5*r →
      dist x (point (Y.A.edge (w i)+1) z) ∈ Icc a A ∧
      ∃ e, InChart z K (Y.A.edge (w i)) e x r l := by
  obtain ⟨a,A,ha,he⟩ := H.annular
  let W := Y.slotApertures Z S i
  have hw : W.hi < 2*P.radius := (Y.slot_confined hz (S.label i)).short
  let α := min (a/10) (min (1/5) ((2*P.radius-W.hi)/6))
  have hα : 0 < α := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  refine ⟨a/2,A+1,α,by positivity,hα,?_⟩
  filter_upwards [H.short_ray,he] with z hq hv
  intro K Hn Hk V r hr x l hf u hu v hv' p hp hx
  have h₀ := lt_min_iff.mp hr
  have h₁ := lt_min_iff.mp h₀.2
  let o := point (Y.A.edge (w i)+1) z
  have ho : dist p o ∈ Icc a A := hv u hu.1 v hv'.1 p hp
  constructor
  · change dist x o ∈ Icc _ _
    constructor
    · linarith [h₀.1,ho.1,dist_triangle p x o]
    linarith [h₁.1,ho.2,dist_triangle x p o,dist_comm x p]
  obtain ⟨Q,hQ,hg⟩ := V.2.2 (w i)
  have hd : dist u v ≤ W.hi := (hq Hn u hu.1 hu.2 v hv'.1 hv'.2).le.trans W.ordered
  have he' : dist p v ≤ W.hi := by
    rcases hp with rfl|rfl
    · exact hd
    rw [dist_self]
    exact W.pos.le.trans W.ordered
  have hv' := mem_closedBall.mp (active_layout V (w i) hv'.1)
  apply Wall.inChart Hk hf hQ hg
  linarith [h₁.2,dist_triangle x v (Y.A.c (w i)),dist_triangle x p v,dist_comm p x]

end Polygon.Transfer.NormalForm.Sectors.Mesh

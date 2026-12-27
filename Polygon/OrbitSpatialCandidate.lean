import Polygon.OrbitSpatialMovingBox
import Polygon.OrbitSpatialTube
import Polygon.OrbitSpatialWalk

/-! # Fixed spatial covers of the potentially contributing configurations

At every sampled time the pair must meet a direct or delayed front,
or lie on an exceptional angular or radial locus. The finite edge labels
are chosen independently at every step. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open Metric
variable {ι : Type}

def previous (i : Fin (n+1)) : Fin (n+1) :=
  Fin.cases (Fin.last n) (fun j => j.castSucc) i

def Candidate (e : Fin (n+1) → Fin N) (t : ℝ) (x : Fin (n+1) → Plane) :=
  ∀ i, ¬ Slab.RegularMiss (e i) (x (previous i)) (x i) t

def Exclude (e : Fin (n+1) → Fin N) (t ε : ℝ) (x : Fin (n+1) → Plane) :=
  ∃ i, ∃ U : Bool → Set Cone.Rays,
    (∀ W : Slab, t-ε < W.lo → W.hi < t+ε → W.Rapid U) ∧
     ∀ᶠ z in 𝓝 (0 : space N), ∀ a ∈ closedBall (x (previous i)) ε,
       ∀ b ∈ closedBall (x i) ε, ∀ d, Slab.readings (e i) a b z d ∈ U d

theorem exclude_of_box {e : Fin (n+1) → Fin N} {x : Fin (n+1) → Plane}
    (i : Fin (n+1)) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (U : Bool → Set Cone.Rays)
    (hu : ∀ W : Slab, t-ρ < W.lo → W.hi < t+ρ → W.Rapid U)
    (h : ∀ᶠ z in 𝓝 (0 : space N), ∀ a ∈ closedBall (x (previous i)) d,
      ∀ b ∈ closedBall (x i) d, ∀ k, Slab.readings (e i) a b z k ∈ U k) :
    ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), Exclude e t w.1 w.2 := by
  have ht : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), w.1 + dist w.2 x < d :=
    (continuous_fst.add (continuous_snd.dist continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd))
  filter_upwards [ht,continuous_fst.continuousAt.eventually (gt_mem_nhds hρ)] with w hw he
  refine ⟨i,U,fun W hl hr => hu W (by linarith) (by linarith),?_⟩
  have hs (k) : closedBall (w.2 k) w.1 ⊆ closedBall (x k) d := by
    intro y hy
    apply mem_closedBall.mpr
    exact (dist_triangle y (w.2 k) _).trans
      ((add_le_add (mem_closedBall.mp hy) (dist_le_pi_dist w.2 x k)).trans hw.le)
  filter_upwards [h] with z hz a ha b hb using hz _ (hs _ ha) _ (hs _ hb)

theorem not_candidate {e : Fin (n+1) → Fin N} {x : Fin (n+1) → Plane}
    (hn : 3 ≤ N) (hc : ¬ Candidate e t x) :
    ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), Exclude e t w.1 w.2 := by
  unfold Candidate at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨ρ,d,hρ,hd,U,hu,h⟩ := hi.box hn
  exact exclude_of_box i hρ hd U hu h

end Polygon.Transfer.NormalForm.Sectors

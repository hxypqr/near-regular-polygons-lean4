import Polygon.OrbitWordParamConePlanarRoute

/-! # Cartesian planar replacement on simultaneous fixed spatial neighborhoods -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}


def wallKernel (W : Slab) (i : Fin N) (z : space N) (x y : Plane) (h p t : ℝ) :=
  (W.test h p t).weakKernel (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y)

lemma planePair_congr (W : Slab) (A : Bool → Finset ℤ)
    {D F : Bool → ℤ → ℝ} (he : ∀ e, ∀ j ∈ A e, D e j = F e j) (h p t : ℝ) :
    W.planePair A D h p t = W.planePair A F h p t := by
  have hh (e : Bool) : W.planeSum (A e) (D e) h p t = W.planeSum (A e) (F e) h p t := by
    exact Finset.sum_congr rfl fun j hj => by rw [he e j hj]
  rw [planePair,planePair,hh,hh]

def Replaced (i : Fin N) (x y : Plane) (T : ℝ)
    (P : Slab → space N → Plane → Plane → ℝ → ℝ → ℝ → ℂ) :=
  ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ a ∈ Metric.closedBall x d, a ∈ interior K.pts →
      ∀ b ∈ Metric.closedBall y d, b ∈ interior K.pts → ∀ h p t : ℝ,
        |p/h|^j * ‖wallKernel W i z a b h p t - P W z a b h p t‖ ≤ C

theorem planar_window (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) (hT : 0 < T)
    (ht : cornerTime 0 i x y ≠ T) :
    Replaced i x y T (fun W z a b => W.planePair (routes i x y T) (trail i z a b)) := by
  have hn : 3 ≤ N := by omega
  have hx := frame_nonzero 0 i hx'
  have hy := frame_nonzero 0 i hy'
  have hs : ∀ e, (readings i x y 0 e).2.1+(readings i x y 0 e).2.2 ≠ T := by
    intro e
    change ‖centerFrame 0 i x‖ + ‖centerFrame 0 i y‖ ≠ T
    rw [point_lens,point_lens]
    exact ht
  obtain ⟨ρ,hρ,U,hU,hu,he⟩ := planar_sheets (x:=readings i x y 0)
    (fun _ => sub_pos.mpr (G.gap i).2) (fun _ => sub_lt_self π (G.gap i).1)
    (fun _ => norm_pos_iff.mpr hx) (fun _ => norm_pos_iff.mpr hy) hT hs
  obtain ⟨d,hd,hh⟩ := moving_pair hn i hx hy hU
  refine ⟨ρ,d,hρ,hd,fun W hl hr j => ?_⟩
  obtain ⟨C,hC,hc⟩ := he W hl hr j
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,(delta_continuous hn i).tendsto.eventually
    (eventually_lt_nhds (obtuse_zero h₅ i))] with z hz hδ
  intro K F a ha ha' b hb hb' u p t
  have hdist : ∀ e, ∀ j ∈ routes i x y T e, distanceAt (readings i a b z e) j =
      trail i z a b e j :=
    fun e j hj => route_eq F i hδ ha' hb' (hu e _ (hz a ha b hb e) j hj).1
  rw [← planePair_congr W _ hdist]
  exact hc _ (F.gap i) _ ((in_sector F i a).mp (interior_mono (body_sector F i) ha'))
    _ ((in_sector F i b).mp (interior_mono (body_sector F i) hb')) (hz a ha b hb) u p t

theorem single_window (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx' : x ≠ point (i+1) 0) (hy' : y ≠ point (i+1) 0) (hT : 0 < T)
    (ht : cornerTime 0 i x y ≠ T)
    (h₁ : routes i x y T false = {0}) (h₂ : routes i x y T true = ∅) :
    Replaced i x y T (fun W _ a b => W.planar (dist a b)) := by
  have H := planar_window h₅ G hx' hy' hT ht
  have he (W : Slab) (z : space N) (a b : Plane) :
      W.planePair (routes i x y T) (trail i z a b) = W.planar (dist a b) := by
    funext h p t
    simp only [planePair,planeSum,h₁,h₂,Finset.sum_singleton,Finset.sum_empty,sub_zero]
    have ht : trail i z a b false 0 = dist a b := by
      change dist (Shear.Path.iso z [] b) a = dist a b
      exact dist_comm b a
    rw [ht,planar_phase]
  simp_rw [he] at H
  exact H

end Polygon.Transfer.NormalForm.Sectors

import Polygon.CapacityCornerCenter
import Polygon.CapacityCornerLipschitz
import Polygon.CapacityCornerLower

/-! Build the entire missed-vertex arc hypothesis from the actual
contact polygons, a regular family of representatives and the ground
state extension already used on the edges. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact Dirichlet OrbitMark
open scoped NNReal

attribute [local instance] Dirichlet.separable

variable {n : ℕ} [NeZero n] {R A : Body} {K : ℕ → Body} {hn : 3 ≤ n} {hR : Regular n R}
    {T : Setting A R (Q hn hR ∘ K) K}

theorem boundary_arc (M : BoundaryModes T.family) {G : ℕ → Plane → ℝ}
    (hg : Ground T.family G) {C : ℝ≥0}
    (h : ∀ᶠ k in atTop, GroundMode (T.family.outer k) (M.u k 0) C) :
    BoundaryArc M ((n:ℝ)/(n-2:ℝ)) := by
  obtain ⟨r,hr,hm⟩ := regular_margin hn
  obtain ⟨d,hd,hd'⟩ := actual_small hn hR T.near_inner 0
  let ρ := min 1 (min r d)
  have hp : 0 < ρ := lt_min zero_lt_one (lt_min hr hd)
  have hu : ρ ≤ 1 := min_le_left _ _
  have hr' : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hs : ρ ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hm' : Margin (normal n) (fun _ => apothem n) (vertex n) ρ :=
    fun i j h₁ h₂ => lt_of_le_of_lt (add_le_add_right hr' _) (hm i j h₁ h₂)
  have m₀ := regular_model hn hR hp hm'
  have he := hd' ρ ⟨hp,hs⟩
  have hi : ∀ᶠ k in atTop, ∀ i, center (w hn hR (K k)) (v hn hR (K k)) ρ i ∈
      interior (T.family.outer k).pts := by
    filter_upwards [he] with k hk i
    have m : Model _ _ _ _ _ := hk.1
    exact m.center_inside i
  obtain ⟨δ,hδ,hmid⟩ := moving_lower M h m₀.center_inside
    (center_limit hn hR T.near_inner ρ) hi
  refine ⟨δ,ρ,arcBound C ρ,hδ,hp,?_⟩
  intro η hη
  have hc := (actual_limit hn hR T.near_inner hp hm').2.2.1
  have ha : ∀ᶠ k in atTop, ∀ i, exponent (w hn hR (K k)) i ≤ (n:ℝ)/(n-2:ℝ) + η :=
    eventually_all.mpr fun i => ((hc i).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hη))).mono fun _ h' => h'.le
  filter_upwards [he,hmid,h,ha,ground_trace M hg] with k hk hmk hf hex hz x hx
  have hv := mem_image_of_mem (optimal (K k) R) hx
  change optimal (K k) R x ∈ optimal (K k) R '' (Q hn hR (K k)).pts.extremePoints ℝ at hv
  rw [hk.1.vertices] at hv
  obtain ⟨i,hi'⟩ := hv
  have m : Model _ _ _ _ _ := hk.1
  have fit : Fits (T.family.outer k) (m.chart i) := m.fits i
  have hm₀ := hmk i
  rw [m.center_eq] at hm₀
  exact ⟨m.chart i,hi',rfl,hex i,fit.smoothSides hf.toRegularMode (hz hf.lip.continuousOn),
    hk.2.1,fit.ground hu hf.lip hf.nonneg hm₀,fit.inside⟩

end Polygon.Capacity.Corner

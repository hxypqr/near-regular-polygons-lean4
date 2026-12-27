import Polygon.CapacityCornerFits
import Polygon.CapacityCornerContact

/-! Uniform sectors at every actual extreme point of the contact
polygon, with the correct spectral cutoff and limiting exponent. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact Dirichlet OrbitMark

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body} {ρ : ℝ}
    {hn : 3 ≤ n} {hR : Regular n R} {A : Body}

theorem Actual.vertices (h : Actual hn hR A ρ) :
    optimal A R '' (Q hn hR A).pts.extremePoints ℝ = range (v hn hR A) := by
  rw [← place_extreme]
  change (Registered hn hR A).pts.extremePoints ℝ = _
  have m : Model _ _ _ _ _ := h
  rw [m.region_eq]
  refine Subset.antisymm ?_ ?_
  · rw [m.frame.hull hn]
    exact extremePoints_convexHull_subset
  rintro _ ⟨i,rfl⟩
  exact m.frame.extreme i

theorem uniform (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R) (j : ℕ) :
    ∃ d > 0, ∀ ρ ∈ Ioc (0:ℝ) d, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      ∀ x ∈ (Q hn hR (K k)).pts.extremePoints ℝ,
      ∃ S : Bessel.Chart, S.vertex = optimal (K k) R x ∧ S.ρ = ρ ∧
        S.ν ≤ (n:ℝ)/(n-2:ℝ) + η ∧ Fits (Registered hn hR (K k)) S ∧
        eigen (Q hn hR (K k)) j * S.ρ^2 ≤ 1 ∧ eigen (Q hn hR (K k)) 0 * S.ρ^2 ≤ 1 := by
  obtain ⟨r,hr,hm⟩ := regular_margin hn
  have hc := (actual_limit hn hR h hr hm).2.2.1
  obtain ⟨d,hd,hg⟩ := actual_small hn hR h j
  refine ⟨d,hd,?_⟩
  intro ρ hρ η hη
  have ha : ∀ᶠ k in atTop, ∀ i, exponent (w hn hR (K k)) i ≤ (n:ℝ)/(n-2:ℝ) + η :=
    eventually_all.mpr fun i => ((hc i).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hη))).mono fun _ h' => h'.le
  filter_upwards [hg ρ hρ,ha] with k hk he x hx
  obtain ⟨hm',hj,h₀⟩ := hk
  have hv := mem_image_of_mem (optimal (K k) R) hx
  rw [hm'.vertices] at hv
  obtain ⟨i,hi⟩ := hv
  have m : Model _ _ _ _ _ := hm'
  exact ⟨m.chart i,hi,rfl,he i,m.fits i,hj,h₀⟩

end Polygon.Capacity.Corner

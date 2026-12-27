import Polygon.CapacityRegularSections
import Polygon.OrbitMark

/-! Simultaneous contact coordinates for all n sides in a single
optimal registration. -/
noncomputable section
namespace Polygon.Capacity.Side
open Filter Metric Tangential OrbitMark
open scoped Topology RealInnerProductSpace

variable {R : Body} {n : ℕ} {K : ℕ → Body}

/-- Each origin c lies on the support line with unit outward normal v,
and parameter 1/2 is the exact contact for the local section. -/
structure Frames (n : ℕ) (R : Body) (K : ℕ → Body) where
  c : Fin n → ℕ → Plane
  v : Fin n → ℕ → Plane
  center : ∀ j, Tendsto (c j) atTop (𝓝 (apothem n • Contact.normal n j))
  normal : ∀ j, Tendsto (v j) atTop (𝓝 (Contact.normal n j))
  support : ∀ j, ∀ᶠ i in atTop, c j i ∈ (aligned (K i) R).pts ∧ ‖v j i‖ = 1 ∧
    ∀ x ∈ (aligned (K i) R).pts, ⟪v j i,x⟫ ≤ ⟪v j i,c j i⟫
  sections : ∀ j, Sections
    (fun i => frame (c j i) (v j i) ⁻¹' (aligned (K i) R).pts)

theorem aligned_sections (hn : 3 ≤ n) (hR : Regular n R) (hK : Approaches K R) :
    Nonempty (Frames n R K) := by
  have hd : Tendsto (fun i => hausdorffDist (aligned (K i) R).pts R.pts) atTop (𝓝 0) := by
    simp_rw [optimal_dist]
    exact hK
  choose c v hc hv hs hsec using regular_sections hn hR hd
  exact ⟨⟨c,v,hc,hv,hs,hsec⟩⟩

namespace Frames

def bodies (F : Frames n R K) (j : Fin n) (i : ℕ) : Set (ℝ × ℝ) :=
  frame (F.c j i) (F.v j i) ⁻¹' (aligned (K i) R).pts

theorem contacts (F : Frames n R K) (j : Fin n) :
    Contact (fun i => height (F.bodies j i)) := (F.sections j).contact

theorem uniform (F : Frames n R K) (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    TendstoUniformlyOn (fun i => height (F.bodies j i)) (fun _ => 0) atTop (Set.Icc a b) :=
  (F.sections j).thin ha hab hb

end Frames
end Polygon.Capacity.Side

import Polygon.CapacityCornerPatch
import Polygon.CapacityCornerStable
import Polygon.CapacityCornerCenter

/-! Complete covering by regular charts and constructed corner charts
for the moving contact polygons. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real MeasureTheory Dirichlet Contact
open scoped NNReal

attribute [local instance] Dirichlet.separable

variable {n : ℕ} [NeZero n] {R A : Body} {K : ℕ → Body} {hn : 3 ≤ n} {hR : Regular n R}
    {T : Setting A R (Q hn hR ∘ K) K}

theorem cover (h : Stable hn hR K) (M : Modes T.family) (j : ℕ) :
    ∃ (ρ δ c : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧ 0 < c ∧
      ∀ k, ∀ p ∈ interior (T.family.outer k).pts,
        RegularChart (M.u k j) (M.u k 0) p c L ∨
          SidePatch T.family k j (M.u k j) (M.u k 0) p ρ δ L := by
  obtain ⟨ρ,hρ,hm,hk⟩ := h.radius T.near_inner j
  have m₀ := regular_model hn hR hρ.1 hm
  have m (k) : Model (T.family.outer k) (w hn hR (K k)) (b hn hR (K k)) (v hn hR (K k)) ρ :=
    (hk k).1
  obtain ⟨δ,hδ,hm'⟩ := M.positive_centers m₀.center_inside
    (center_limit hn hR T.near_inner ρ) (fun k => (m k).center_inside)
  obtain ⟨C,hC⟩ := M.regular j
  obtain ⟨D,hD⟩ := M.regular 0
  let L := max 1 (max (arcBound C ρ) (arcBound D ρ))
  obtain ⟨ε,hε,he⟩ := patch_radius hρ.1 hδ L
  obtain ⟨c,B,hc,ha⟩ := M.away j ε hε
  refine ⟨ρ,δ,c/((B:ℝ)+1),L,hρ.1,hδ,by positivity,?_⟩
  intro k p hp
  by_cases hu : Away (T.family.outer k) ε p
  · exact Or.inl (scale_regular (ha k p hp hu) (le_max_left _ _))
  right
  unfold Away at hu
  push Not at hu
  obtain ⟨x,hx,h₁⟩ := hu
  rw [(m k).region_eq,(m k).frame.hull hn] at hx
  obtain ⟨i,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨hr,t,ht,ht'⟩ := (m k).polar hp i
  obtain ⟨h₂,h₃⟩ := he _ h₁
  have hm'' := hm' k i
  rw [(m k).center_eq] at hm''
  exact M.patch ((m k).fits i) rfl hρ.2 (hk k).2.1 (hk k).2.2 hm'' (hC k) (hD k)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) ⟨hr,h₂⟩ ht h₃ ht'

def boundaryModes (h : Stable hn hR K) (M : Modes T.family) : BoundaryModes T.family :=
  ⟨M.u,M.v,M.represents,fun i p hp => (M.positive i p hp).ne',M.differentiable,
    cover h M,M.limit_nonzero,M.converges⟩

end Polygon.Capacity.Corner

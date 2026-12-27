import Polygon.CapacityBesselModeEquation

/-! Boundary regularity of the scalar representative suffices for
the Bessel equation. The eigenvalue comes from the weak equation of
the physical domain. -/

noncomputable section
namespace Polygon.Capacity
open Filter Set MeasureTheory Real Side
open scoped Topology NNReal

attribute [local instance] Dirichlet.separable

namespace Bessel.Chart
variable (S : Chart)

structure SmoothSides (f : Plane → ℝ) : Prop where
  continuous : ContinuousOn f S.closedSector
  regular : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 π, ContDiffAt ℝ 2 f (S.point r t)
  left : ∀ r ∈ Icc (0:ℝ) 1, f (S.point r 0) = 0
  right : ∀ r ∈ Icc (0:ℝ) 1, f (S.point r π) = 0

lemma point_mem_cut {r t : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo 0 π) :
    S.point r t ∈ S.cut S.ρ := by
  let q := (S.ρ*r,t / S.ν)
  have hν := zero_lt_one.trans_le S.low
  have hq : q ∈ S.rect S.ρ :=
    ⟨⟨mul_pos S.radius_pos hr.1, mul_lt_of_lt_one_right S.radius_pos hr.2⟩,
      div_pos ht.1 hν, div_lt_div_of_pos_right ht.2 hν⟩
  exact ⟨_,⟨q,hq,rfl⟩,S.polar_point q⟩

end Bessel.Chart

namespace Dirichlet
variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

def ScalarMode (F : Family A R P K) (i j : ℕ) (f : Plane → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
    inclusion A ((F.spaces.pair i).outerMode j) p = f p

theorem ScalarMode.classical {i j : ℕ} {f : Plane → ℝ} {S : Bessel.Chart}
    (h : ScalarMode F i j f) (hs : S.cut S.ρ ⊆ interior (F.outer i).pts)
    (hd : S.SmoothSides f) : S.Classical f (eigen (P i) j) := by
  refine ⟨hd.continuous,hd.regular,hd.left,hd.right,?_⟩
  intro r hr t ht
  exact F.representative_equation i j h (hs (S.point_mem_cut hr ht))
    (hd.regular r hr t (Ioo_subset_Icc_self ht))

def SidePatch (F : Family A R P K) (i j : ℕ) (f g : Plane → ℝ) (p : Plane)
    (ρ δ : ℝ) (L : ℝ≥0) : Prop :=
  ∃ (S : Bessel.Chart) (r θ : ℝ),
    S.cut S.ρ ⊆ interior (F.outer i).pts ∧ S.SmoothSides f ∧ S.SmoothSides g ∧
    eigen (P i) j * S.ρ^2 ≤ 1 ∧ eigen (P i) 0 * S.ρ^2 ≤ 1 ∧
    (∀ t ∈ Icc 0 π, |S.outer f t| ≤ L*π) ∧ S.Ground g δ L ∧ S.ρ = ρ ∧
    r ∈ Ioo 0 (ρ/2) ∧ θ ∈ Ioo 0 (π/S.ν) ∧
    Expansion.modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2 ∧
    p = S.vertex + r • Bessel.ray (S.β + θ)

theorem SidePatch.planar {i j : ℕ} {f g : Plane → ℝ} {p : Plane} {ρ δ : ℝ} {L : ℝ≥0}
    (h : SidePatch F i j f g p ρ δ L) (hf : ScalarMode F i j f) (hg : ScalarMode F i 0 g) :
    PlanarPatch f g p ρ δ L := by
  obtain ⟨S,r,θ,hs,h₁,h₂,h₃,h₄,hu,hp,h'⟩ := h
  exact ⟨S,eigen (P i) j,eigen (P i) 0,r,θ,
    ⟨hf.classical hs h₁,hg.classical hs h₂,(eigen_pos _ _).le,(eigen_pos _ _).le,h₃,h₄,hu,hp⟩,h'⟩

end Dirichlet
end Polygon.Capacity

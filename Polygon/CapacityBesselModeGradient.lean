import Polygon.CapacityBesselLocalGradient
import Polygon.CapacityBesselGroundMode

/-! The sector gradient formula follows from the scalar representative
of the outer mode and geometric inclusion of the open sector. -/

noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory OrbitMark Metric Real
open scoped NNReal Topology

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

theorem PlanarModes.gradient (M : PlanarModes F) (i j : ℕ) :
    ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts → ContDiffAt ℝ 2 (M.u i j) p →
      ((F.spaces.pair i).outerMode j).val p = Strict.grad (M.u i j) p := by
  let W := F.spaces.pair i
  have hw : W.outerMode j ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode j),(W.outerMode j).val) ∈ Strict.H0 (F.outer i) := hw
  let U := interior (F.outer i).pts ∩ {p | ContDiffAt ℝ 2 (M.u i j) p}
  have ho : IsOpen U := isOpen_interior.inter (isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 2 (M.u i j) p from hp).eventually (by simp))
  have he : ∀ᵐ p ∂volume, p ∈ U → inclusion A (W.outerMode j) p = M.u i j p := by
    filter_upwards [M.represents i j] with p hp h
    exact hp h.1
  filter_upwards [Strict.local_gradient hh ho (fun _ h => h.2) he] with p hp h₁ h₂
  exact hp ⟨h₁,h₂⟩

def ModeArc (M : PlanarModes F) (ν₀ : ℝ) : Prop :=
  ∃ (δ ρ : ℝ) (L : ℝ≥0), 0 < δ ∧ 0 < ρ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ v ∈ (P i).pts.extremePoints ℝ,
      ∃ S : Bessel.Chart, S.vertex = optimal (K i) R v ∧ S.ρ = ρ ∧
        S.ν ≤ ν₀ + η ∧ S.Classical (M.u i 0) (eigen (P i) 0) ∧ eigen (P i) 0 * S.ρ^2 ≤ 1 ∧
        S.Ground (M.u i 0) δ L ∧ S.cut S.ρ ⊆ interior (F.outer i).pts

theorem ModeArc.sector {M : PlanarModes F} {ν₀ : ℝ} (H : ModeArc M ν₀) :
    SectorArc F ν₀ := by
  obtain ⟨δ,ρ,L,hδ,hρ,hh⟩ := H
  refine ⟨δ,ρ,L,hδ,hρ,?_⟩
  intro η he
  filter_upwards [hh η he] with i hi v hv
  obtain ⟨S,hv',hr,hν,h,h₁,hp,hs⟩ := hi v hv
  refine ⟨S,M.u i 0,hv',hr,hν,h,h₁,hp,?_⟩
  filter_upwards [M.gradient i 0] with p hgrad hcut
  have hh' : ContDiffAt ℝ 2 (M.u i 0) p := by
    rcases hcut with ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rw [S.polar_point]
    exact h.inner_smooth hq.1 hq.2
  rw [hgrad (hs hcut) hh',Strict.grad_norm]

end Polygon.Capacity.Dirichlet

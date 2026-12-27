import Polygon.CapacityBesselModeInputs
import Polygon.CapacityBesselHelmholtz

/-! The chosen scalar representative of each outer eigenmode satisfies
the pointwise eigenvalue equation at its interior C² points. -/

noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set MeasureTheory Filter Strict
open scoped Topology

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

theorem Family.outer_equation (F : Family A R P K) (i j : ℕ) :
    ∀ y ∈ Strict.tests (F.outer i),
      inner ℝ ((F.spaces.pair i).outerMode j).val y.2 =
      eigen (P i) j * inner ℝ (inclusion A ((F.spaces.pair i).outerMode j)) y.1 := by
  intro y hy
  obtain ⟨w,rfl⟩ := represent (F.q i).inside ((Strict.tests _).le_topologicalClosure hy)
  let W := F.spaces.pair i
  have hw : w ∈ W.Q := (Strict.tests _).le_topologicalClosure hy
  have hv : W.embed (W.outerMode j) = W.u j := by
    rw [Capacity.Pair.outerMode,map_smul,W.outer,smul_inv_smul₀ (eigen_pos (P i) j).ne']
  change inner ℝ (W.outerMode j) w =
    eigen (P i) j * inner ℝ (W.embed (W.outerMode j)) (W.embed w)
  rw [hv,Capacity.Pair.outerMode,real_inner_smul_left,W.q_weak _ _ hw]

theorem Family.representative_equation (F : Family A R P K) (i j : ℕ)
    {f : Plane → ℝ} (he : ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
      inclusion A ((F.spaces.pair i).outerMode j) p = f p) {p : Plane}
    (hp : p ∈ interior (F.outer i).pts) (hd : ContDiffAt ℝ 2 f p) :
    lap f p = -eigen (P i) j * f p := by
  let W := F.spaces.pair i
  have hw : W.outerMode j ∈ W.Q := W.Q.smul_mem _ (W.q_mem _)
  have hh : (inclusion A (W.outerMode j),(W.outerMode j).val) ∈ Strict.H0 (F.outer i) := hw
  exact Strict.local_helmholtz hh (F.outer_equation i j) he hp hd

theorem PlanarModes.equation (M : PlanarModes F) (i j : ℕ) {p : Plane}
    (hp : p ∈ interior (F.outer i).pts) (hd : ContDiffAt ℝ 2 (M.u i j) p) :
    lap (M.u i j) p = -eigen (P i) j * M.u i j p :=
  F.representative_equation i j (M.represents i j) hp hd

end Polygon.Capacity.Dirichlet

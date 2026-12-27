import Polygon.StrictRayleigh
import Polygon.CapacityBody

/-! Represent the Dirichlet energy space by its gradient component.
Poincaré's inequality gives a unique scalar representative and a
bounded linear inclusion into L² of the plane. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology

def space (A : Body) : Submodule ℝ Strict.Vector where
  carrier := {w | ∃ u, (u,w) ∈ Strict.H0 A}
  zero_mem' := ⟨0,(Strict.H0 A).zero_mem⟩
  add_mem' := by
    rintro w z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(Strict.H0 A).add_mem hu hv⟩
  smul_mem' := by
    rintro r w ⟨u,hu⟩
    exact ⟨r • u,(Strict.H0 A).smul_mem r hu⟩

variable {A : Body} {u v : Strict.Scalar} {w : Strict.Vector}

lemma poincare (h : (u,w) ∈ Strict.H0 A) :
    ‖u‖ ≤ (Real.sqrt (eigen A 0))⁻¹ * ‖w‖ := by
  have hl := Strict.lower (K := A) (z := (u,w)) h
  change eigen A 0 * ‖u‖^2 ≤ ‖w‖^2 at hl
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr (eigen_pos A 0))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (eigen_pos A 0).le]
  exact hl

lemma scalar_unique (hu : (u,w) ∈ Strict.H0 A) (hv : (v,w) ∈ Strict.H0 A) : u = v := by
  have h : (u-v,w-w) ∈ Strict.H0 A := (Strict.H0 A).sub_mem hu hv
  have hl := poincare h
  rw [sub_self,norm_zero,mul_zero] at hl
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))

def value (w : space A) : Strict.Scalar := Classical.choose w.property

lemma value_mem (w : space A) : (value w,w.val) ∈ Strict.H0 A :=
  Classical.choose_spec w.property

def scalar (A : Body) : space A →ₗ[ℝ] Strict.Scalar where
  toFun := value
  map_add' w z := scalar_unique (value_mem _) ((Strict.H0 A).add_mem (value_mem w) (value_mem z))
  map_smul' r w := scalar_unique (value_mem _) ((Strict.H0 A).smul_mem r (value_mem w))

def inclusion (A : Body) : space A →L[ℝ] Strict.Scalar :=
  (scalar A).mkContinuous (Real.sqrt (eigen A 0))⁻¹ (fun w => poincare (value_mem w))

lemma pair_mem (w : space A) : (inclusion A w,w.val) ∈ Strict.H0 A := value_mem w

lemma inclusion_eq (w : space A) (hu : (u,w.val) ∈ Strict.H0 A) : inclusion A w = u :=
  scalar_unique (pair_mem w) hu

def realize (A : Body) : space A →L[ℝ] Strict.Pair := (inclusion A).prod (space A).subtypeL

def domain (A K : Body) : Submodule ℝ (space A) := (Strict.H0 K).comap (realize A).toLinearMap

theorem domain_mono (A : Body) {K Q : Body} (h : K.pts ⊆ Q.pts) :
    domain A K ≤ domain A Q := fun _ hw => Strict.extend h hw

theorem domain_closed (A K : Body) : IsClosed (domain A K : Set (space A)) :=
  (Strict.tests K).isClosed_topologicalClosure.preimage (realize A).continuous

end Polygon.Capacity.Dirichlet

import Polygon.OrbitHexWaveFlux

/-! Localized tests on two polygons that agree on the cutoff support.
The mismatch between the two equations consists exactly of two terms
on the transition set of the cutoff. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Set
open scoped RealInnerProductSpace

structure Shared (K Q : Body) (χ : Plane → ℝ) : Prop where
  smooth : Trials.Smooth χ
  ambient : ∀ x ∈ tsupport χ, x ∈ interior K.pts ↔ x ∈ interior Q.pts

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

variable {K Q : Body} {χ : Plane → ℝ} (B : Multiplier χ) (S : Shared K Q χ)

lemma Shared.reverse (S : Shared K Q χ) : Shared Q K χ :=
  ⟨S.smooth, fun x hx => (S.ambient x hx).symm⟩

include S in
theorem transfer (u : H K) : ∃ z : H Q,
    embed Q z = B.scalar (embed K u) ∧
    grad Q z = B.vector (grad K u) + B.deriv (embed K u) := by
  have hs : tsupport χ ∩ interior K.pts ⊆ interior Q.pts :=
    fun x hx => (S.ambient x hx.1).mp hx.2
  have hm : (B.scalar (embed K u),B.vector (grad K u) + B.deriv (embed K u)) ∈
      Polygon.Strict.H0 Q := B.maps S.smooth hs (pair_mem u.val)
  let w : space Q := ⟨_,_,hm⟩
  exact ⟨⟨w,pair_mem w⟩,inclusion_eq w hm,rfl⟩

lemma scalar_comm (v w : Sca) : ⟪v,B.scalar w⟫ = ⟪B.scalar v,w⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.scalar_eq v,B.scalar_eq w] with x hv hw
  rw [hv,hw,Real.inner_apply,Real.inner_apply]
  ring

lemma vector_comm (v w : Vec) : ⟪v,B.vector w⟫ = ⟪w,B.vector v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.vector_eq v,B.vector_eq w] with x hv hw
  rw [hv,hw,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

def defect (u : H K) (z : H Q) :=
  ⟪grad Q z,B.deriv (embed K u)⟫ - ⟪grad K u,B.deriv (embed Q z)⟫

include S in
theorem mismatch {u v w : ℝ → H K} (W : Solution u v w)
    (t : ℝ) (i : ℕ) :
    ⟪embed K (w t),B.scalar (embed Q (b Q i))⟫ +
      eigen Q i * ⟪embed K (u t),B.scalar (embed Q (b Q i))⟫ =
    defect B (u t) (b Q i) := by
  obtain ⟨y,hy,hy'⟩ := transfer B S.reverse (b Q i)
  obtain ⟨z,hz,hz'⟩ := transfer B S (u t)
  have h1 : ⟪embed K (w t),embed K y⟫ + ⟪grad K (u t),grad K y⟫ = 0 := W.equation t y
  have h2 : ⟪grad Q (b Q i),grad Q z⟫ =
      eigen Q i * ⟪embed Q (b Q i),embed Q z⟫ := Tail.Physical.weak Q i z
  rw [hy,hy',inner_add_right] at h1
  rw [hz,hz',inner_add_right,vector_comm B (grad Q (b Q i)),
    real_inner_comm (B.scalar (embed K (u t))) (embed Q (b Q i)),← scalar_comm] at h2
  unfold defect
  linarith

end Polygon.Hexagon.Packet.Energy.Patch

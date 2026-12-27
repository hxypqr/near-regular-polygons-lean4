import Polygon.OrbitShearRayRecovery
import Polygon.OrbitShearCoreArms

/-! The acceptance test for a nested core arm only uses determinant
signs of the two independently developed endpoints at each cut in
the reduced list. In particular it makes no reference to a flight
time, wave trace or spectral window. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark Billiard Filter Topology
variable {n b : ℕ} [NeZero n] {A : Piece n → Prop} {K : Body} {D : Axis.Atlas n}
  {U : Compression.Target n} {c : Bool}

def checklist (h₅ : 5 ≤ n) (c : Bool) (i : Fin n) (a b : ℕ) : Prop :=
  Cuts 0 (vertex n i) (vertex n (stop c i)) (Path.sideWord (decoder n) (loops h₅ c i) c i a b)

theorem check_iff (P : Axis.Pictures D A) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hK : Regular n K) (hR : D.Reflects) (hm : Matches c b U) (hb : 0 < b)
    (i : Fin n) {a : ℕ} (ha : 0 < a) :
    Trajectory K ((arm P h₅ h₆ hR hm hb i).leg a) 0 ↔ checklist h₅ c i a b := by
  rw [Label.physical h₅ hK _ ha,Through,point_zero,point_zero]
  rfl

theorem checked_copy (P : Axis.Pictures D A) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hK : Regular n K) (hR : D.Reflects) (hm : Matches c b U) (hb : 0 < b)
    (i : Fin n) {a : ℕ} (ha : 0 < a) (h : checklist h₅ c i a b)
    (g : DihedralGroup n) (rev : Bool) :
    ∀ᶠ x in 𝓝 (0 : space n), Trajectory (OrbitFactor.body (by omega) hK x)
      (instanceLeg h₅ ((arm P h₅ h₆ hR hm hb i).leg a) g rev) x := by
  let L := arm P h₅ h₆ hR hm hb i
  have hh := (check_iff P h₅ h₆ hK hR hm hb i ha).mpr h
  exact L.stable_copy h₅ hK ha ((L.physical h₅ hK ha).mp hh) (instance_copy _ _ _ _)

end Polygon.Transfer.Shear.Core

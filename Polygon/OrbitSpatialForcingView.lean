import Polygon.OrbitSpatialForcingAnchor

/-! # Uniform bounds for signed physical readings on successive sheets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma view_bound (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n))
    (f : Ambient) : ‖view K z c i f‖ ≤ 2 * ‖f‖ := by
  rw [view,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (fold_bound _ _ _ _).trans_eq (by rw [Region.norm_pull])

lemma massView_bound (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n))
    (f : Ambient) : ‖massView K z c i f‖ ≤ 2 * ‖f‖ :=
  ((closed K).norm_orthogonalProjectionOnto_apply_le _).trans (view_bound K z c i f)

lemma massView_gap (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n))
    (f g : Ambient) : ‖massView K z c i f - massView K z c i g‖ ≤ 2 * ‖f-g‖ := by
  rw [← map_sub]
  exact massView_bound K z c i _

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

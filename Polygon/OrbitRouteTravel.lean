import Polygon.OrbitRouteSweep
import Polygon.OrbitRouteAngles

/-! # Angular exclusion along physical flights and at terminal charts -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray Angular
variable {n : ℕ} [NeZero n] {x : space n} {K : Body} {i : Fin n}
    {B r a ρ T s : ℝ} {d u y v : Plane} {w : List (Fin n)}

theorem Sweep.away (H : NearTable x K) (hr : 0 < r) (hρ : r ≤ ρ)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (h : ∀ c ∈ centers x i B r, a/2 ≤ InnerProductGeometry.angle d c)
    (hu' : InnerProductGeometry.angle d u ≤ a/16)
    (hw : Sweep x K (point i x + ρ • d) u T w y v) (hT : T ≤ B) (j : Fin n) :
    (ρ+T)*a/16 ≤ dist y (point j x) := by
  have hc := hw.run
  rw [hu,mul_one] at hc
  have hv := run_tip H hc hT (u:=w) (by omega) i j
  have hs := (angular_separation hr hρ hw.nonnegative ha ha' hd hu h hu' hv).1
  have he : Path.iso x w y - point i x = ρ • d + T • u := by
    rw [hw.unfold_point,line];abel
  rw [← he,dist_sub_right,IsometryEquiv.dist_eq] at hs
  exact hs

theorem Sweep.prefix_away (H : NearTable x K) (hr : 0 < r) (hρ : r ≤ ρ)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (h : ∀ c ∈ centers x i B r, a/2 ≤ InnerProductGeometry.angle d c)
    (hu' : InnerProductGeometry.angle d u ≤ a/16)
    (hw : Sweep x K (point i x + ρ • d) u T w y v) (hT : T ≤ B)
    (hs : 0 ≤ s) (hst : s ≤ T) :
    ∃ (z l : List (Fin n)) (p q : Plane), w = z ++ l ∧
      Sweep x K (point i x + ρ • d) u s z p q ∧
      ∀ j, (ρ+s)*a/16 ≤ dist p (point j x) := by
  obtain ⟨z,l,p,q,hw',hz⟩ := hw.cut hs hst
  exact ⟨z,l,p,q,hw',hz,hz.away H hr hρ ha ha' hd hu h hu' (hst.trans hT)⟩

theorem Sweep.terminal_chart (H : NearTable x K) (hr : 0 < r) (hρ : r ≤ ρ)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (h : ∀ c ∈ centers x i B r, a/2 ≤ InnerProductGeometry.angle d c)
    (hu' : InnerProductGeometry.angle d u ≤ a/16)
    (hw : Sweep x K (point i x + ρ • d) u T w y v) (hT : T ≤ B)
    {z : List (Fin n)} (hz : z.length ≤ w.length + 2) (j : Fin n)
    {p : Plane} (hp : dist y p ≤ r*a/32) (κ η : ℝ) (hκ : 0 < κ) (hη : 0 ≤ η) :
    let Y := Path.iso x w p
    let V := Path.iso x z (point j x)
    Y ≠ V ∧ κ*a/32 < ‖κ • u + η • unitDir (Y-V)‖ := by
  have hc := hw.run
  rw [hu,mul_one] at hc
  have hv := run_tip H hc hT hz i j
  have hy : dist (ρ • d + T • u) (Path.iso x w p - point i x) ≤ r*a/32 := by
    have he : Path.iso x w y - point i x = ρ • d + T • u := by
      rw [hw.unfold_point,line];abel
    rw [← he,dist_sub_right,IsometryEquiv.dist_eq]
    exact hp
  have hh := (angular_separation hr hρ hw.nonnegative ha ha' hd hu h hu' hv).2
    _ hy κ η hκ hη
  simpa only [sub_left_inj,ne_eq,sub_sub_sub_cancel_right] using hh

end Polygon.Transfer.Shear.Billiard

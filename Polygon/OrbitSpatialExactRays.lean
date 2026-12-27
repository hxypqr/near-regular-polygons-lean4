import Polygon.OrbitSpatialExactTimes

/-! # Translation of the two ends of a direct or diffracted segment -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan


def entering (G : CornerPlan e T X) (i : Fin (k+1)) := unitDir (X i - G.before i)

def leaving (G : CornerPlan e T X) (i : Fin (k+1)) := unitDir (G.after i - X i)

theorem Located.align (H : G.Located R) (hv : ¬G.Varies R) {i : Fin (k+1)}
    (hi : X i ∈ interior R.pts) : G.entering i = G.leaving i :=
  (G.critical hv i).interior_case (H.ne_before i) (H.ne_after i) hi

theorem Located.seam_align (H : G.Located R) (hv : ¬G.Varies R)
    (hn : 3 ≤ n) (hR : Regular n R) (i : Fin (k+1)) :
    ∃ w : List (Fin n), w.length ≤ 1 ∧ ∀ t : ℝ,
      Path.iso 0 w (X i + t • G.leaving i) = X i + t • G.entering i := by
  have A := (Billiard.nearby hn hR).self_of_nhds
  have B := (Tail.Fan.normal_data hn hR).self_of_nhds
  rw [regular_zero hn hR] at A B
  obtain ⟨w,hw,hs⟩ := (G.critical hv i).seam A B (H.ne_before i) (H.ne_after i)
    (H.inside i) (H.off i)
  exact ⟨w,hw,fun t => by simpa only [zero_add,Ray.line,entering,leaving] using hs t⟩

theorem radial_enter (x c : Plane) (hx : x ≠ c) (t : ℝ) (ht : 0 ≤ dist x c + t) :
    dist (x+t • unitDir (x-c)) c = dist x c + t := by
  have he : x+t • unitDir (x-c)-c = (dist x c+t) • unitDir (x-c) := by
    rw [add_smul,dist_eq_norm,Angular.radial]
    abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
    unit_norm (sub_ne_zero.mpr hx),mul_one]

theorem radial_leave (x c : Plane) (hx : x ≠ c) (t : ℝ) (ht : 0 ≤ dist x c - t) :
    dist (x+t • unitDir (c-x)) c = dist x c - t := by
  have he : unitDir (c-x) = -unitDir (x-c) := by
    rw [unitDir,← neg_sub x c,norm_neg,smul_neg]
    rfl
  rw [he,smul_neg,← neg_smul,sub_eq_add_neg]
  exact radial_enter x c hx _ ht

theorem direct_shift (z : space n) (w : List (Fin n)) (x y : Plane)
    (hx : x ≠ Path.iso z w y) (s t : ℝ) (ht : 0 ≤ dist (Path.iso z w y) x + t - s) :
    dist (Path.iso z w (y + t • unitDir (y - Path.iso z w.reverse x)))
      (x + s • unitDir (Path.iso z w y - x)) = dist (Path.iso z w y) x + t - s := by
  have hs := Straight.segment z w x y t
  simp only [Ray.line] at hs
  rw [hs,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht,unit_norm (sub_ne_zero.mpr hx.symm),mul_one]

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

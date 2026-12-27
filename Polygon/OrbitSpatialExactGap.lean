import Polygon.OrbitSpatialExactGeometry

/-! # Global longitudinal lower bound and propagation of transverse equality -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

private theorem radius_bound (s a : ℝ) :
    s ≤ √(s^2 + a^2) ∧ (√(s^2 + a^2) = s → a = 0) := by
  have he := Real.sq_sqrt (show 0 ≤ s^2 + a^2 by positivity)
  constructor
  · exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
      (by rw [sq_abs,he]; exact le_add_of_nonneg_right (sq_nonneg _)))
  intro h
  rw [h] at he
  nlinarith

theorem gap_bound (G : CornerPlan e T X) (i : Fin (k+1)) (b s t a c : ℝ) (hb : b^2 = 1) :
    T i + t - s ≤ G.developedGap b s t a c i ∧
    (G.developedGap b s t a c i = T i + t - s →
      (i ∈ G.cuts → c = 0) ∧ (a = 0 → c = 0)) := by
  by_cases hi : i ∈ G.cuts
  · let x := dist (X (previous i)) (tip (e i+1))
    let y := dist (X i) (tip (e i+1))
    have ht : x+y = T i := G.corner i hi
    have hx := radius_bound (x-s) a
    have hy := radius_bound (y+t) c
    simp only [developedGap,if_pos hi]
    change T i + t - s ≤ √((x-s)^2+a^2) + √((y+t)^2+c^2) ∧
      (√((x-s)^2+a^2) + √((y+t)^2+c^2) = T i + t - s → _)
    refine ⟨by linarith [hx.1,hy.1],fun h => ?_⟩
    have hz := hy.2 (by linarith [hx.1,hy.1])
    exact ⟨fun _ => hz,fun _ => hz⟩
  simp only [developedGap,if_neg hi]
  have hx := radius_bound (T i+t-s) (b*c-a)
  refine ⟨hx.1,fun h => ⟨fun he => (hi he).elim,fun ha => ?_⟩⟩
  have hu := hx.2 h
  rw [ha,sub_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (by intro he; simp [he] at hb)

theorem propagate_frame (z : Samples k) (i : Fin (k+1)) (hi : z i = 0)
    (h : ∀ j, z (previous j) = 0 → z j = 0) : z = 0 := by
  have hx (t : ℕ) : z (i+(t:Fin (k+1))) = 0 := by
    induction t with
    | zero => simpa using hi
    | succ t ih =>
      apply h
      rw [previous_sub,Nat.cast_succ,← add_assoc,add_sub_cancel_right]
      exact ih
  funext j
  simpa only [Fin.cast_val_eq_self,add_sub_cancel,Pi.zero_apply] using hx (j-i).val

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

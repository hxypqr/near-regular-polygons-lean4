import Polygon.BridgeEdgeFrame
import Polygon.CapacityModeConvergence

/-! # The normal ground-state limit on every side, folded at the midpoint -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential OrbitMark
open Set Filter Topology Metric Real CornerRate.Kernel

variable {n : ℕ} [NeZero n] {R : Body} {x : ℝ}

omit [NeZero n] in
lemma map_frame (hn : 3 ≤ n) (hR : Regular n R)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) (i j : Fin n) (x y : ℝ)
    (hc : Q (point hn hR i edge).val = (point hn hR j edge).val)
    (hx : Q (point hn hR i x).val = (point hn hR j y).val)
    (hx' : x ∈ Icc (0:ℝ) 1) (hy' : y ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Q (frame (anchor i) (normal n i) (x,t)) = frame (anchor j) (normal n j) (y,t) := by
  have he : edge ∈ Icc (0:ℝ) 1 := by norm_num [edge]
  simp only [point,offset_eq he,sub_self,zero_smul,add_zero,map_smul] at hc
  have hv := (smul_right_injective Plane (geom hn).2.2.2.ne') hc
  simp only [point,offset_eq hx',offset_eq hy'] at hx
  unfold frame anchor
  rw [map_sub,map_smul Q t,hv]
  exact congrArg (· - t • normal n j) hx

lemma folded_square (hn : 3 ≤ n) (hR : Regular n R)
    (i : Fin n) (hx : x ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    pointMode R 0 (frame (anchor i) (normal n i) (x,t)) ^ 2 =
      pointMode R 0 (Chord.point n (fold x) t) ^ 2 := by
  have he : edge ∈ Icc (0:ℝ) 1 := by norm_num [edge]
  have hs := Ioo_subset_Icc_self hx
  let j := Side.zeroSide hn
  rw [ground_square (invariant_shift hR (-i)),map_frame hn hR _ i j x x
    (side_shift hn hR i he) (side_shift hn hR i hs) hs hs]
  have hfx : fold x ∈ Icc (0:ℝ) 1 := ⟨le_min hs.1 (sub_nonneg.mpr hs.2),
    (min_le_left ..).trans hs.2⟩
  have hc : Chord.point n (fold x) t = frame (anchor j) (normal n j) (fold x,t) := by
    have he' := frame_foot hn hR j hfx
    simp only [frame,zero_smul,sub_zero] at he'
    rw [frame,he',foot,Chord.point,Chord.forward_eq hn,show j = 0 from rfl,zero_add]
  rw [hc]
  rcases min_choice x (1-x) with h|h
  · rw [show fold x = x from h]
  rw [show fold x = 1-x from h]
  have hu := side_reflect hn hR he
  rw [show 1-edge = edge by norm_num [edge]] at hu
  have hv : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  rw [ground_square (mirror hR),map_frame hn hR _ j j x (1-x) hu (side_reflect hn hR hs) hs hv]

lemma folded_limit (hn : 3 ≤ n) (hR : Regular n R) (M : LimitModes R)
    (i : Fin n) (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => (M.rep 0 (frame (anchor i) (normal n i) (x,t)) / t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (groundWeight n R (fold x))) := by
  have h₀ : 0 < fold x := lt_min hx.1 (sub_pos.mpr hx.2)
  have h₁ : fold x < 1 := (min_le_left ..).trans_lt hx.2
  apply (actual_ground hn hR _ h₀ h₁).congr
  intro t
  rw [M.rep_ground,div_pow,div_pow,mul_pow,M.sign,one_mul,folded_square hn hR i hx]

end SideKernel.Edge
end Polygon

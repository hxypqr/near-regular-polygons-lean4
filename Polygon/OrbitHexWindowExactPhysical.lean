import Polygon.OrbitHexWindowExactStrict
import Polygon.OrbitShearRecutLaunch

/-! # Physical trajectories under the three hexagon arrivals

Every selected arm is longer than the diameter. Its open billiard
trajectory therefore realizes both endpoint directions and gives the
same marked action as every stationary spelling of that arm. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Set OrbitMark Physical Transfer Transfer.Shear Transfer.Shear.Billiard
open Transfer.Shear.Axis Transfer.Ray
variable {K : Body} {L : Leg 6} {j : Fin 12} {i : Fin 3}

lemma segment_long (j : Fin 12) (i : Fin 3) : 2 < segment j i := by
  obtain ⟨m,⟨p,hp,hp',hm⟩,he⟩ := segment_selected j i
  have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have hs : (4:ℝ) < (m:ℝ) := by exact_mod_cast (show 4 < m by omega)
  nlinarith [(segment_root j i).1]

lemma selected_hits (hl : L.length 0 = segment j i) : L.word ≠ [] := by
  intro hw
  have he := norm_sub_le (vertex 6 L.finish) (vertex 6 L.start)
  rw [vertex_norm (by decide),vertex_norm (by decide),r6] at he
  have ht : 2 < L.length 0 := hl.symm ▸ segment_long j i
  rw [Leg.length,hw,unfolded,Physical.point_zero,Physical.point_zero] at ht
  linarith

lemma selected_trajectories (hK : Regular 6 K) (hl : L.length 0 = segment j i)
    (hm : PhysicalLeg K L 0) : Trajectory K L 0 ∧ Trajectory K (rev L) 0 := by
  have hw := selected_hits hl
  have ht := hm.resolve_left hw
  have H := regular (by decide : 3 ≤ 6) hK
  exact ⟨ht,(Billiard.physical H _ (by simpa [rev] using hw)).mpr
    (Cuts.reverse H ((Billiard.physical H L hw).mp ht))⟩

lemma trajectory_angle (hK : Regular 6 K) (ht : Trajectory K L 0) :
    Axis.bearing L ∈ Ioo (0:ℝ) (wedge 6) := by
  have hn : 5 ≤ 6 := by decide
  refine ⟨(InnerProductGeometry.angle_nonneg _ _).lt_of_ne ?_,?_⟩
  · intro hz
    have hh := Billiard.inward hn hK ht
    change 0 = Axis.bearing L at hz
    rw [launch_vector hn hK ht,← hz] at hh
    simp [turn,rot_apply,real_inner_smul_right,J_inner_self] at hh
  rw [wedge,mul_div_assoc]
  linarith [bearing_upper hn hK ht]

end Polygon.Hexagon.Packet

namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Hexagon Hexagon.Packet
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12} {C : CornerPlan e T X}

theorem hex_circuit (hK : Regular 6 K) (h : C.Located K) (hv : ¬C.Varies K)
    (hc : C.cuts.card = 3) (f : Equiv.Perm (Fin 3))
    (hf : ∀ i, length hc (f i) = Hexagon.Packet.segment j i) :
    ∃ D : Circuit 6 3, Aligned hc K D.legs ∧
      ∀ i, Trajectory K (D.legs i) 0 ∧ Trajectory K (Physical.rev (D.legs i)) 0 := by
  obtain ⟨M,ha⟩ := aligned hc (by decide) hK h hv
  have he (u) : (M u).length 0 = Hexagon.Packet.segment j (f.symm u) := by
    rw [ha.time,←hf,Equiv.apply_symm_apply]
  have ht (u) := selected_trajectories (L:=M u) (j:=j) (i:=f.symm u) hK (he u) (ha.physical u)
  have hj (i) : (M (i-1)).finish = (M i).start := by
    rw [ha.target,sub_add_cancel,ha.origin]
  suffices hh : ∀ i, StrictJoint 6 (alpha M i) (betaRay M i) from ⟨⟨M,hj,hh⟩,ha,ht⟩
  intro i
  have hh : ¬Geometric (M (i-1)) (M i) := by
    intro hg
    have hh := geometric_product (by decide : 5 ≤ 6) hg
    rw [he,he] at hh
    exact segment_product_ne j (f.symm.injective.ne
      (show i-1 ≠ i by fin_cases i <;> decide)) hh
  unfold Geometric at hh
  dsimp only at hh
  have hle : alpha M i ∈ Ioo 0 (wedge 6) := by
    rw [alpha,←hj i]
    exact trajectory_angle (L:=Physical.rev (M (i-1))) hK (ht (i-1)).2
  have hre : betaRay M i ∈ Ioo 0 (wedge 6) := trajectory_angle (L:=M i) hK (ht i).1
  exact ⟨hle,hre,fun h => hh (.inl h),fun h => hh (.inr h)⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan


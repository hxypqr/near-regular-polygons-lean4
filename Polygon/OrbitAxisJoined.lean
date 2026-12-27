import Polygon.OrbitAxisSeam
import Polygon.OrbitAxisVariation

/-! # First variation of the phase on a joined axis

The development includes the moving chart at each cut. The resulting
distance bound is saturated at the reference polygon, so the derivative
of the full phase is exactly the derivative of the actual arm lengths. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


namespace Join
variable (J : G.Join)

def times (z : space n) (i : Fin (k+1)) := J.shift i 0 0 z

lemma flip_dist (z : space n) (i : Fin (k+1)) (q : Plane) :
    dist (Path.iso z (J.word i).reverse q) (X i) = dist q (Path.iso z (J.word i) (X i)) := by
  rw [Path.iso_reverse,←(Path.iso z (J.word i)).dist_eq ((Path.iso z (J.word i))⁻¹ q) (X i)]
  simp

lemma prefix_bound (z : space n) (i : Fin (k+1)) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    dist (Path.iso z (J.route i d) (X (i+(d:Fin (k+1))))) (point (e i+1) z) ≤
      movedRadial e X z i + segmentTime (J.times z) i d := by
  induction d with
  | zero => simp only [route,segmentTime,Finset.range_zero,Finset.sum_empty,
      Nat.cast_zero,add_zero]; exact le_rfl
  | succ d ih =>
    have ht := hd d (by omega)
    have hs := ih fun j hj => hd j (by omega)
    rw [Nat.cast_succ,←add_assoc i,route,List.append_assoc,Path.iso_append,segmentTime,
      Finset.sum_range_succ,←add_assoc (movedRadial _ _ _ _),add_comm (movedRadial _ _ _ _ + _)]
    refine (dist_triangle _ (Path.iso z (J.route i d) (X (i+(d:Fin (k+1))))) _).trans
      (add_le_add ?_ hs)
    change dist ((Path.iso z (J.route i d)) _) ((Path.iso z (J.route i d)) _) ≤ _
    rw [IsometryEquiv.dist_eq,Path.iso_append]
    change dist (Path.iso z (J.word _).reverse _) (X _) ≤ _
    rw [J.flip_dist,times,shift,leg,zero_smul,zero_smul,add_zero,add_zero,Beam.pathLength,
      if_pos (Finset.mem_compl.mpr ht),previous_sub,add_sub_cancel_right]
    exact le_rfl

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

lemma arm_bound (z : space n) (i : Fin r) :
    dist (Path.iso z (J.arm hc i) (point (label hc (i+1)) z)) (point (label hc i) z) ≤
      movedRadial e X z (atSlot hc i) + charge hc (J.times z) i -
        movedRadial e X z (atSlot hc (i+1)) := by
  have hp := J.prefix_bound z _ _ (no_intermediate hc i)
  rw [eq_sub_of_add_eq (CutOrder.arrival hc i)] at hp
  let W := Path.iso z (J.route (atSlot hc i) (between hc i))
  rw [arm,Path.iso_append]
  refine ((dist_triangle _ (W (last hc i)) _).trans (add_le_add le_rfl hp)).trans_eq ?_
  change dist (W (Path.iso z (J.word (atSlot hc (i+1)-1)).reverse (point (label hc (i+1)) z)))
    (W (last hc i)) + _ = _
  rw [IsometryEquiv.dist_eq,last,J.flip_dist,dist_comm (point _ _),charge,Finset.sum_range_succ,
    CutOrder.arrival,times,shift,leg,zero_smul,zero_smul,add_zero,add_zero,Beam.pathLength,
    if_neg (by simpa using marked hc (i+1)),previous_sub]
  simp only [segmentTime,cornerTime,beams,movedRadial,label]
  ring

theorem phase_bound (z : space n) :
    ArmRecord.phaseLength (label hc) (J.arm hc) z ≤ ∑ j, J.times z j := by
  have he := Equiv.sum_comp (Equiv.addRight (1:Fin r))
    (fun i => movedRadial e X z (atSlot hc i))
  simp only [Equiv.coe_addRight] at he
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => J.arm_bound hc z i)).trans_eq ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,he,partition]
  ring

omit [NeZero r] [NeZero n] in
private lemma envelope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {A : E →L[ℝ] ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : HasFDerivAt g A 0) (h : IsLocalMin (g-f) 0) :
    A.toLinearMap = (fderiv ℝ f 0).toLinearMap := by
  have h' := h.fderiv_eq_zero
  rw [fderiv_sub hg.differentiableAt hf,hg.fderiv,sub_eq_zero] at h'
  rw [h']

set_option maxHeartbeats 540000 in
theorem variation_arm (H : G.Located R) (hn : 3 ≤ n) :
    (J.variation (fun _ => 1)).toLinearMap = ArmRecord.first (label hc) (J.arm hc) := by
  let f := ArmRecord.phaseLength (label hc) (J.arm hc)
  let g := fun z => ∑ j, J.times z j
  have ht (i) : dist (Path.iso 0 (J.arm hc i) (point (label hc (i+1)) 0))
      (point (label hc i) 0) = length hc i :=
    (J.straight_arm hc H i).length (H.spaced.axis_length_pos hc i).le
      (unit_norm (sub_ne_zero.mpr (H.off _ _)))
  have hf : DifferentiableAt ℝ f 0 := by
    apply DifferentiableAt.fun_sum
    intro i _
    let a := label hc i
    let b := label hc (i+1)
    have hm (d : Fin n) : DifferentiableAt ℝ (point d) 0 :=
      differentiableAt_const _ |>.add (read d).differentiableAt
    have h' : DifferentiableAt ℝ (fun z => Path.iso z (J.arm hc i) (point b z)) 0 :=
      ((iso_analytic hn (point a 0) (point b 0) (J.arm hc i)).differentiableAt (by simp)).comp
        (f:=fun z => (z,point a z,point b z)) 0
        (differentiableAt_id.prodMk ((hm _).prodMk (hm _)))
    have hne := (H.spaced.axis_length_pos hc i).trans_eq (ht i).symm
    simp only [dist_eq_norm] at hne ⊢
    exact (h'.sub (hm a)).norm ℝ (norm_pos_iff.mp hne)
  have hg : HasFDerivAt g (J.variation (fun _ => 1)) 0 := by
    simp only [Join.variation,one_smul]
    exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
      (J.shift_variation H hn i).self_of_nhds)
  have he : g 0 = f 0 := by
    have h₀ (i) : J.times 0 i = T i := by
      simpa [times] using! (J.shift_time H i).self_of_nhds
    simp only [g,f,ArmRecord.phaseLength,h₀,ht,duration]
  have hm : IsLocalMin (g-f) 0 := Eventually.of_forall fun z => by
    rw [Pi.sub_apply,he,sub_self,Pi.sub_apply]
    exact sub_nonneg.mpr (J.phase_bound hc z)
  exact envelope hf hg hm

end Join

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

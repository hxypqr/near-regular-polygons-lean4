import Polygon.OrbitAxisArm

/-! # The developed arm and the moving critical phase have the same first variation

The full broken path dominates the developed chord for all vertex
positions. At a fixed interior stationary point the two lengths agree,
so their derivatives agree as well. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


def movedRadial (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (z : space n)
    (i : Fin (k+1)) := dist (X i) (point (e i+1) z)

def moves (G : CornerPlan e T X) (z : space n) (i : Fin (k+1)) := G.slide i 0 0 z

lemma prefix_bound (G : CornerPlan e T X) (z : space n) (i : Fin (k+1)) (d : ℕ)
    (hd : ∀ j < d, i+(j:Fin (k+1))+1 ∉ G.cuts) :
    dist (Path.iso z (G.pathPrefix i d) (X (i+(d:Fin (k+1))))) (point (e i+1) z) ≤
      movedRadial e X z i + segmentTime (G.moves z) i d := by
  induction d with
  | zero => simp only [pathPrefix,segmentTime,Finset.range_zero,Finset.sum_empty,
      Nat.cast_zero,add_zero]; exact le_rfl
  | succ d ih =>
    have ht := hd d (by omega)
    have hs := ih fun j hj => hd j (by omega)
    rw [Nat.cast_succ,←add_assoc i,pathPrefix,Path.iso_append,segmentTime,Finset.sum_range_succ,
      ←add_assoc (movedRadial _ _ _ _),add_comm (movedRadial _ _ _ _ + _)]
    refine (dist_triangle _ (Path.iso z (G.pathPrefix i d) (X (i+(d:Fin (k+1))))) _).trans
      (add_le_add ?_ hs)
    change dist ((Path.iso z (G.pathPrefix i d)) _) ((Path.iso z (G.pathPrefix i d)) _) ≤ _
    rw [IsometryEquiv.dist_eq,moves,slide,zero_smul,zero_smul,add_zero,add_zero,Beam.pathLength,
      if_pos (Finset.mem_compl.mpr ht),previous_sub,add_sub_cancel_right]
    exact le_rfl

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

lemma word_bound (z : space n) (i : Fin r) :
    dist (Path.iso z (pathWord hc i) (point (label hc (i+1)) z)) (point (label hc i) z) ≤
      movedRadial e X z (atSlot hc i) + charge hc (G.moves z) i -
        movedRadial e X z (atSlot hc (i+1)) := by
  have hp := G.prefix_bound z _ _ (no_intermediate hc i)
  rw [eq_sub_of_add_eq (CutOrder.arrival hc i)] at hp
  have he := (dist_triangle (Path.iso z (pathWord hc i) (point (label hc (i+1)) z))
    (Path.iso z (pathWord hc i) (last hc i)) (point (label hc i) z)).trans (add_le_add le_rfl hp)
  refine he.trans_eq ?_
  rw [IsometryEquiv.dist_eq,dist_comm (point _ _),charge,Finset.sum_range_succ,CutOrder.arrival,
    moves,slide,zero_smul,zero_smul,add_zero,add_zero,Beam.pathLength,
    if_neg (by simpa using marked hc (i+1)),previous_sub]
  simp only [segmentTime,cornerTime,beams,movedRadial,label,last]
  ring

theorem phase_bound (z : space n) :
    ArmRecord.phaseLength (label hc) (pathWord hc) z ≤ ∑ j, G.moves z j := by
  have he := Equiv.sum_comp (Equiv.addRight (1:Fin r))
    (fun i => movedRadial e X z (atSlot hc i))
  simp only [Equiv.coe_addRight] at he
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => word_bound hc z i)).trans_eq ?_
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
theorem Located.variation_word (H : G.Located R) (hn : 3 ≤ n) (hv : ¬G.Varies R)
    (hx : ∀ i, X i ∈ interior R.pts) :
    (G.variation (fun _ => 1)).toLinearMap = ArmRecord.first (label hc) (pathWord hc) := by
  let f := ArmRecord.phaseLength (label hc) (pathWord hc)
  let g := fun z => ∑ j, G.moves z j
  have ht (i) : dist (Path.iso 0 (pathWord hc i) (point (label hc (i+1)) 0))
      (point (label hc i) 0) = length hc i :=
    (H.straight_word hc hv hx i).length (H.spaced.axis_length_pos hc i).le
      (unit_norm (sub_ne_zero.mpr (H.off _ _)))
  have hf : DifferentiableAt ℝ f 0 := by
    apply DifferentiableAt.fun_sum
    intro i _
    let a := label hc i
    let b := label hc (i+1)
    have hm (d : Fin n) : DifferentiableAt ℝ (point d) 0 :=
      differentiableAt_const _ |>.add (read d).differentiableAt
    have h' : DifferentiableAt ℝ (fun z => Path.iso z (pathWord hc i) (point b z)) 0 :=
      ((iso_analytic hn (point a 0) (point b 0) (pathWord hc i)).differentiableAt (by simp)).comp
        (f:=fun z => (z,point a z,point b z)) 0
        (differentiableAt_id.prodMk ((hm _).prodMk (hm _)))
    have hne := (H.spaced.axis_length_pos hc i).trans_eq (ht i).symm
    simp only [dist_eq_norm] at hne ⊢
    exact (h'.sub (hm a)).norm ℝ (norm_pos_iff.mp hne)
  have hg : HasFDerivAt g (G.variation (fun _ => 1)) 0 := by
    simp only [CornerPlan.variation,one_smul]
    exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
      (H.slide_variation hn i).self_of_nhds)
  have he : g 0 = f 0 := by
    have h₀ (i) : G.moves 0 i = T i := by
      simpa [moves] using! (H.slide_time i).self_of_nhds
    simp only [g,f,ArmRecord.phaseLength,h₀,ht,duration]
  have hm : IsLocalMin (g-f) 0 := Eventually.of_forall fun z => by
    rw [Pi.sub_apply,he,sub_self,Pi.sub_apply]
    exact sub_nonneg.mpr (phase_bound hc z)
  exact envelope hf hg hm

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

import Polygon.OrbitStageUniform

/-! # Closed local records for prescribed passages
A finite word records either the apex or a visible angular image.
The equality of lengths below is closed even if a cut approaches a
side. A single record therefore works for an entire support rectangle. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard CornerRate

abbrev Letter := Fin 4

def ray : Letter → Beam.Image := ![⟨false,0⟩,⟨false,0⟩,⟨true,0⟩,⟨true,-1⟩]

def source (i : Fin n) (a : Letter) (x : Plane) :=
  if a = 0 then tip (i+1) else Path.iso 0 (imageWord i (ray a).1 (ray a).2) x

def target (i : Fin n) (a : Letter) (y : Plane) :=
  if a = 0 then tip (i+1) else Path.iso 0 (imageWord i (ray a).1 (ray a).2).reverse y

def Exact (i : Fin n) (a : Letter) (x y : Plane) (t : ℝ) : Prop :=
  if a = 0 then cornerTime 0 i x y = t
  else |angleAt (readings i x y 0 (ray a).1) (ray a).2| ≤ π - Tail.Fan.delta (0:space n) i ∧
    dist (target i a y) x = t

variable {e : Fin (S.degree+1) → Fin n} {u : Fin (S.degree+1) → Letter}

def Aligned (e : Fin (m+1) → Fin n) (u : Fin (m+1) → Letter) (X : Fin (m+1) → Plane)
    (i : Fin (m+1)) :=
  let a := source (e i) (u i) (X (previous i))
  let b := target (e (i+1)) (u (i+1)) (X (i+1))
  dist a b = dist (X i) a + dist (X i) b

def Encoded (P : Subdivision hn hR L) (ℓ : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin n) (u : Fin (S.degree+1) → Letter)
    (X : Fin (S.degree+1) → Plane) :=
  (∀ i, X i ∈ outerRegion n (body hn hR 0) ℓ) ∧
    (∀ i, Exact (e i) (u i) (X (previous i)) (X i) (elapsed P S i)) ∧ ∀ i, Aligned e u X i

theorem Encoded.reference (h : Encoded P ℓ S e u X) : Reference P ℓ S e X := by
  refine ⟨h.1,fun i => ?_⟩
  have hh := h.2.1 i
  unfold Exact at hh
  split at hh
  · exact .inl hh
  next hi =>
    have ht := hh.2
    rw [target,if_neg hi] at ht
    exact .inr ⟨_,wallWord_mem _ _ _,ht⟩

theorem source_cont (i : Fin n) (a : Letter) : Continuous (source i a) := by
  unfold source
  split_ifs
  · exact continuous_const
  exact (Shear.Path.iso 0 _).continuous

theorem target_cont (i : Fin n) (a : Letter) : Continuous (target i a) := by
  unfold target
  split_ifs
  · exact continuous_const
  exact (Shear.Path.iso 0 _).continuous


theorem encoded_compact (hℓ : 0 < ℓ) (P : Subdivision hn hR L)
    (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin n) (u : Fin (S.degree+1) → Letter) :
    IsCompact {X | Encoded P ℓ S e u X} := by
  let K := {X : Fin (S.degree+1) → Plane | ∀ i, X i ∈ outerRegion n (body hn hR 0) ℓ}
  have hk : IsCompact K := by
    simpa [K,Set.pi,Set.setOf_forall] using
      (isCompact_pi_infinite (s:=fun _ : Fin (S.degree+1) =>
        outerRegion n (body hn hR 0) ℓ) (fun _ => outer_compact n _ ℓ))
  have hf (i : Fin (S.degree+1)) (a : Letter) :
      ContinuousOn (fun X : Fin (S.degree+1) → Plane =>
        |angleAt (readings (e i) (X (previous i)) (X i) 0 (ray a).1) (ray a).2|) K := by
    intro X hx
    let j := e i
    have hv (b : Fin (S.degree+1)) : centerFrame 0 j (X b) ≠ 0 := frame_nonzero _ _ <|
      dist_pos.mp ((half_pos hℓ).trans_le ((hx b).2 _))
    have hc : Continuous (centerFrame (0:space n) j) :=
      (show Isometry (centerFrame (0:space n) j) from fun a b => by
        rw [edist_dist,edist_dist,centerFrame,Region.frame_dist]).continuous
    let D := fun v : Fin (S.degree+1) → Plane => (Tail.Fan.delta (0:space n) j,
       centerFrame 0 j (v (previous i)), centerFrame 0 j (v i))
    have hD : Continuous D := continuous_const.prodMk
      ((hc.comp (continuous_apply (A:=fun _ => Plane) (previous i))).prodMk
        (hc.comp (continuous_apply (A:=fun _ => Plane) i)))
    have ha := (rays_cont (ray a).1 (hv (previous i)) (hv i)
      (Tail.Fan.delta 0 j)).tendsto.comp (hD.tendsto X)
    have ht : Continuous (fun r : Cone.Rays => |angleAt r (ray a).2|) := by
      unfold angleAt; fun_prop
    exact ((ht.tendsto _).comp ha).mono_left nhdsWithin_le_nhds
  have he (i : Fin (S.degree+1)) : IsClosed (K ∩ {X |
      Exact (e i) (u i) (X (previous i)) (X i) (elapsed P S i)}) := by
    unfold Exact
    split_ifs
    · exact hk.isClosed.inter (isClosed_eq (by unfold cornerTime;fun_prop) continuous_const)
    rw [setOf_and,← inter_assoc]
    exact ((hf i (u i)).preimage_isClosed_of_isClosed hk.isClosed
      (isClosed_Iic (a:=π - Tail.Fan.delta (0:space n) (e i)))).inter
      (isClosed_eq (((target_cont (e i) (u i)).comp (continuous_apply (A:=fun _ => Plane) i)).dist
        (continuous_apply (previous i))) continuous_const)
  have hi (i : Fin (S.degree+1)) : IsClosed {X | Aligned e u X i} := by
    have ha := (source_cont (e i) (u i)).comp
      (continuous_apply (previous i) (A:=fun _ => Plane))
    have hb := (target_cont (e (i+1)) (u (i+1))).comp
      (continuous_apply (i+1) (A:=fun _ => Plane))
    exact isClosed_eq (ha.dist hb) (((continuous_apply i).dist ha).add
      ((continuous_apply i).dist hb))
  have hd : {X | Encoded P ℓ S e u X} =
      K ∩ ((⋂ i, K ∩ {X | Exact (e i) (u i) (X (previous i)) (X i) (elapsed P S i)}) ∩
        ⋂ i, {X | Aligned e u X i}) := by
    ext X
    simp only [Encoded,mem_setOf_eq,mem_inter_iff,mem_iInter,K]
    grind
  rw [hd]
  exact hk.inter_right ((isClosed_iInter he).inter (isClosed_iInter hi))

end Stage
end Polygon.Transfer.NormalForm.Sectors

import Polygon.OrbitWordParamConeDynamicWindow
import Polygon.OrbitShearReflect

/-! # Actual moving angles of the two unfolded rays at each diffraction -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n]

def opening (i : Fin n) (x : space n) : ℝ :=
  InnerProductGeometry.angle (movedSide i x) (-movedSide (i-1) x)

def approachRay (l : Leg n) (x : space n) : Plane :=
  unfolded l.start l.word.reverse x - point l.finish x

def departRay (l : Leg n) (x : space n) : Plane :=
  unfolded l.finish l.word x - point l.start x

def incident (D : Circuit n (m+1)) (i : Fin (m+1)) (x : space n) : ℝ :=
  InnerProductGeometry.angle (movedSide (D.legs i).start x) (approachRay (D.legs (i-1)) x)

def departing (D : Circuit n (m+1)) (i : Fin (m+1)) (x : space n) : ℝ :=
  InnerProductGeometry.angle (movedSide (D.legs i).start x) (departRay (D.legs i) x)

def marked (D : Circuit n (m+1)) (x : space n) : Field m := fun i e =>
  (opening (D.legs i).start x, if e then incident D i x + departing D i x
    else incident D i x - departing D i x)

private lemma wedge_lt : wedge n < π := by
  unfold wedge
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact sub_lt_self _ (by positivity)

lemma opening_zero (hn : 5 ≤ n) (i : Fin n) : opening i 0 = wedge n := by
  have hn' : 3 ≤ n := by omega
  have hu : shift (1:Fin n) (side (i-1)) = side i := by
    rw [shifted_side,add_comm,sub_add_cancel]
  have hi : inner ℝ (side i) (side (i-1)) = cos (2 * π / n) := by
    rw [← hu,shift,OrbitMark.rotation_apply,rot_apply,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,J_inner_self,side_unit hn',
      turn_angle hn',mul_div_assoc]
    ring
  rw [opening,movedSide_zero,movedSide_zero,InnerProductGeometry.angle,
    inner_neg_right,norm_neg,side_unit hn',side_unit hn',hi,mul_one,div_one,← cos_pi_sub]
  exact arccos_cos (wedge_pos hn).le wedge_lt.le

lemma incident_zero (D : Circuit n (m+1)) (i : Fin (m+1)) :
    incident D i 0 = alpha D.legs i := by
  rw [incident,movedSide_zero]
  rfl

lemma departing_zero (D : Circuit n (m+1)) (i : Fin (m+1)) :
    departing D i 0 = betaRay D.legs i := by
  rw [departing,movedSide_zero]
  rfl

lemma marked_zero (hn : 5 ≤ n) (D : Circuit n (m+1)) :
    marked D 0 = angles D := by
  funext i e
  simp only [marked,angles,Circuit.angle,opening_zero hn,incident_zero,departing_zero]

private lemma smooth_angle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Plane} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0)
    (hu' : u 0 ≠ 0) (hv' : v 0 ≠ 0)
    (h : InnerProductGeometry.angle (u 0) (v 0) ∈ Set.Ioo (0:ℝ) π) :
    ContDiffAt ℝ 2 (fun x => InnerProductGeometry.angle (u x) (v x)) 0 := by
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1
  rw [cos_pi,InnerProductGeometry.cos_angle] at h₁
  rw [cos_zero,InnerProductGeometry.cos_angle] at h₂
  have hd := (hu.inner ℝ hv).div ((hu.norm ℝ hu').mul (hv.norm ℝ hv'))
    (mul_ne_zero (norm_ne_zero_iff.mpr hu') (norm_ne_zero_iff.mpr hv'))
  exact (contDiffAt_arccos h₁.ne' h₂.ne).comp 0 hd

private lemma smoothSide (i : Fin n) : ContDiffAt ℝ 2 (movedSide i) 0 :=
  (point_smooth (i+1)).sub (point_smooth i)

private lemma side_ne (hn : 3 ≤ n) (i : Fin n) : movedSide i 0 ≠ 0 := by
  rw [← norm_ne_zero_iff,movedSide_zero,side_unit hn]
  exact one_ne_zero

theorem marked_smooth (hn : 5 ≤ n) (D : Circuit n (m+1)) :
    ContDiffAt ℝ 2 (marked D) 0 := by
  have hn' : 3 ≤ n := by omega
  apply contDiffAt_pi.mpr
  intro i
  have ho : ContDiffAt ℝ 2 (opening (D.legs i).start) 0 := by
    refine smooth_angle (smoothSide _) (smoothSide _).neg (side_ne hn' _)
      (neg_ne_zero.mpr (side_ne hn' _)) ?_
    change opening (D.legs i).start 0 ∈ Set.Ioo (0:ℝ) π
    rw [opening_zero hn]
    exact ⟨wedge_pos hn,wedge_lt⟩
  have hi : ContDiffAt ℝ 2 (incident D i) 0 := by
    have h := (D.strict i).left
    refine smooth_angle (smoothSide _) ((unfolded_smooth hn' _ _).sub (point_smooth _))
      (side_ne hn' _) ?_ ?_
    · change incoming (D.legs (i-1)) ≠ 0
      rw [← norm_ne_zero_iff,Shear.incoming_norm hn']
      exact (D.length_pos _).ne'
    · change incident D i 0 ∈ Set.Ioo (0:ℝ) π
      rw [incident_zero]
      exact ⟨h.1,h.2.trans wedge_lt⟩
  have hd : ContDiffAt ℝ 2 (departing D i) 0 := by
    have h := (D.strict i).right
    refine smooth_angle (smoothSide _) ((unfolded_smooth hn' _ _).sub (point_smooth _))
      (side_ne hn' _) (sub_ne_zero.mpr (D.legs i).nonzero) ?_
    change departing D i 0 ∈ Set.Ioo (0:ℝ) π
    rw [departing_zero]
    exact ⟨h.1,h.2.trans wedge_lt⟩
  apply contDiffAt_pi.mpr
  intro e
  cases e
  · exact ho.prodMk (hi.sub hd)
  · exact ho.prodMk (hi.add hd)


theorem along_arc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Prop} (x : E) (he : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, P (h • t • x) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have ht : Tendsto (fun h : ℝ => h * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hi.mul_const ‖x‖
  filter_upwards [ht.eventually (gt_mem_nhds hr),self_mem_nhdsWithin]
    with h hsmall hpos t ht
  change 0 < h at hpos
  apply hs
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_smul,Real.norm_of_nonneg hpos.le,
    Real.norm_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    hpos.le).trans_lt hsmall

theorem marked_near (hn : 5 ≤ n) (D : Circuit n (m+1)) (x : space n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      Near D K h (marked D (h • t • x)) := by
  have hd := (marked_smooth hn D).differentiableAt (by norm_num)
  obtain ⟨b,hb,he⟩ := hd.hasFDerivAt.isBigO_sub.exists_pos
  refine ⟨b * ‖x‖,by positivity,?_⟩
  filter_upwards [along_arc x he.bound,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hh hpos hu t ht i e
  change 0 < h at hpos
  have hm : ‖h • t • x‖ ≤ h * ‖x‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hpos.le
  have hu' : h ≤ √h := by nlinarith [sq_sqrt hpos.le,sqrt_nonneg h]
  have hz : ‖marked D (h • t • x) - marked D 0‖ ≤ b * ‖h • t • x‖ := by
    simpa only [sub_zero] using hh t ht
  rw [← marked_zero hn D]
  refine (dist_le_pi_dist _ _ e).trans ((dist_le_pi_dist _ _ i).trans ?_)
  rw [dist_eq_norm,mul_assoc,mul_comm ‖x‖]
  exact hz.trans (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))) hb.le)


end Cone

end Polygon.Transfer.NormalForm

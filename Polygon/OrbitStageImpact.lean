import Polygon.OrbitStagePrescribed
import Polygon.OrbitAbsentStep

/-! # A closed angle bound along an actual side reflection -/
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
variable {p q x y v : Plane} {e j : Fin n} {a b d t : ℝ}
def VisibleAt (e : Fin n) (x y : Plane) :=
  ∀ j : Fin n, e = j ∨ e = j+1 → ∃ k : ℤ, (k = 0 ∨ k = -1) ∧
    |angleAt (readings j x y 0 true) k| ≤ π - Tail.Fan.delta (0:space n) j ∧ (imageWord j true k).reverse = [e]

private lemma incidence (h₅ : 5 ≤ n) (h : Regular n R) (hp : p ∈ edge 0 e) (he : e = j ∨ e = j+1) :
    ∃ k : ℤ, (k = 0 ∨ k = -1) ∧ angleAt (readings j p p 0 true) k = 0 ∧ (imageWord j true k).reverse = [e] := by
  have H := regular (Nat.le_trans (by decide : 3 ≤ 5) h₅) h
  have G := (normal_data (Nat.le_trans (by decide : 3 ≤ 5) h₅) h).self_of_nhds
  rw [regular_zero _ h] at G
  have hv : centerFrame 0 j p ≠ 0 := frame_nonzero _ _ fun he =>
    Set.disjoint_left.mp (H.table.noVertex e) hp (he.symm ▸ H.vertex (j+1))
  have hp' : p ∈ R.pts := (H.inside p).mpr fun i => by
    by_cases hi : e = i
    · subst i; exact (H.hit_eq hp).le
    exact (H.hit_strict hi hp).le
  have hθ := (closed_reading G j hp' hv).1
  have hu := OnRay.physical G hp' hv
  have ha : Tangential.face (theta 0 e) p = CornerRate.support R.pts (theta 0 e) := by
    have hh := H.hit_eq hp
    rw [Billiard.face,line_face G,div_eq_iff (G.positive _).ne',one_mul] at hh
    exact hh
  rcases he with rfl|rfl
  · obtain ⟨u,hu,hf,_⟩ := hu.lower
    erw [map_sub,ha,(G.ends e).2,sub_self] at hf
    have hz : Sector.azimuth (centerFrame 0 e p) = 0 := by
      by_contra hne
      exact (neg_neg_of_pos (mul_pos hu (sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hθ.1 (Ne.symm hne)) (by linarith [hθ.2,(G.gap e).1])))).ne hf.symm
    exact ⟨0,Or.inl rfl,by simp [angleAt,readings,physicalRays,signedAngle,hz],rfl⟩
  obtain ⟨u,hu,hf,_⟩ := hu.upper G
  erw [map_sub,ha,(G.ends (j+1)).1,sub_self] at hf
  have hz : Sector.azimuth (centerFrame 0 j p) = π-Tail.Fan.delta (0:space n) j := by
    by_contra hne
    exact (neg_neg_of_pos (mul_pos hu (sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr (lt_of_le_of_ne hθ.2 hne)) (by linarith [hθ.1,(G.gap j).1])))).ne hf.symm
  exact ⟨-1,Or.inr rfl,by norm_num [angleAt,readings,physicalRays,signedAngle,hz]; ring,rfl⟩

lemma visibility_near (h₅ : 5 ≤ n) (h : Regular n R) (hp : p ∈ edge 0 e) :
    ∀ᶠ a : Plane × Plane in 𝓝 (p,p), VisibleAt e a.1 a.2 := by
  apply eventually_all.mpr
  intro j
  by_cases he : e = j ∨ e = j+1
  · obtain ⟨k,hk',hk,hw⟩ := incidence h₅ h hp he
    have H := regular (Nat.le_trans (by decide : 3 ≤ 5) h₅) h
    have hv : centerFrame 0 j p ≠ 0 := frame_nonzero _ _ fun eq =>
      Set.disjoint_left.mp (H.table.noVertex e) hp (eq.symm ▸ H.vertex (j+1))
    have hc : Continuous (centerFrame (0:space n) j) :=
      (show Isometry (centerFrame (0:space n) j) from fun a b => by
        rw [edist_dist,edist_dist,centerFrame,Region.frame_dist]).continuous
    let D := fun a : Plane × Plane => (Tail.Fan.delta (0:space n) j, centerFrame 0 j a.1, centerFrame 0 j a.2)
    have hD : Continuous D := continuous_const.prodMk
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    have ha := (rays_cont true hv hv (Tail.Fan.delta 0 j)).tendsto.comp (hD.tendsto (p,p))
    have ht : Continuous (fun u : Cone.Rays => |angleAt u k|) := by unfold angleAt; fun_prop
    filter_upwards [((ht.tendsto _).comp ha).eventually
      (gt_mem_nhds (show |angleAt (readings j p p 0 true) k| < π - Tail.Fan.delta (0:space n) j by
        rw [hk,abs_zero]
        exact sub_pos.mpr (((normal_data (Nat.le_trans (by decide : 3 ≤ 5) h₅) h).self_of_nhds).gap j).2))]
      with z hz _ using ⟨k,hk',hz.le,hw⟩
  exact Eventually.of_forall fun _ h' => False.elim (he h')


theorem chart_side {i : Fin (S.degree+1)} (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hs : Y.ShortPair Z η) (hη : η ≤ P.radius) (hp : p ∈ edge 0 e)
    (hy : y ∈ Y.A.supports (w i)) (hpy : dist p y ≤ elapsed P S i) :
    e = Y.A.edge (w i) ∨ e = Y.A.edge (w i)+1 := by
  have hv := Y.fine.valid.self_of_nhds
  rw [regular_zero _ hR] at hv
  have ht := Y.slot_confined hz (S.label i)
  let j := Y.A.edge (w i)
  have hi : e = j ∨ e = j+1 := by
    by_contra! hh
    have H := regular hn hR
    obtain ⟨Q,hQ,hg'⟩ := hv.2.2 (w i)
    have hpc : dist p (Y.A.c (w i)) < 3*P.radius := by
      have hyc := (Metric.mem_closedBall.mp (Y.fine.support _ hy)).trans
        (hs.1.le.trans hη)
      have hlt : elapsed P S i < 2*P.radius := ht.captures.high.trans ht.short
      linarith [dist_triangle p y (Y.A.c (w i))]
    apply (lt_irrefl (1:ℝ))
    refine (H.hit_eq hp).symm.trans_lt ((H.strict p).mp ((hg' p hpc).mpr ?_) e)
    rw [mem_interior_iff_mem_nhds,hQ]
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hpc),
      (Billiard.face 0 j).continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds (H.hit_strict hh.1 hp)),
      (Billiard.face 0 (j+1)).continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds (H.hit_strict hh.2 hp))]
      with q hq h₁ h₂ using ⟨Metric.ball_subset_closedBall hq,h₁.le,h₂.le⟩
  exact hi

open scoped Fin.CommRing in
theorem chart_vertex {i : Fin (S.degree+1)} (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hs : Y.ShortPair Z η) (hη : η ≤ P.radius) (hy : y ∈ Y.A.supports (w i))
    (hpy : dist (tip e) y < elapsed P S i) : e = Y.A.edge (w i)+1 := by
  let j := Y.A.edge (w i)
  have hinges (u : Fin n) (hu : tip e ∈ closure (edge 0 u)) : u = j ∨ u = j+1 := by
    obtain ⟨p,hp,hb⟩ := mem_closure_iff_nhds.mp hu (ball y (elapsed P S i))
      (isOpen_ball.mem_nhds (mem_ball.mpr hpy))
    exact chart_side hz hs hη hb hy (mem_ball.mp hp).le
  rcases hinges e (segment_subset_closure_openSegment (left_mem_segment ..)) with he|he
  · have hu : tip e ∈ closure (edge 0 (e-1)) := by
      unfold Billiard.edge
      rw [sub_add_cancel]
      exact segment_subset_closure_openSegment (right_mem_segment ..)
    have hz : (2 : Fin n) ≠ 0 := by
      intro h
      have u : (2:ℕ) % n = 0 := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega)] at u
      omega
    exfalso
    apply hz
    apply add_left_cancel (a:=j)
    rw [add_zero,←one_add_one_eq_two]
    rcases hinges (e-1) hu with h|h
    · have ha : j+1 = j := (congrArg (·+1) h.symm).trans ((sub_add_cancel _ _).trans he)
      rw [←add_assoc,ha,ha]
    rw [←add_assoc,←h,sub_add_cancel,he]
  exact he

end Stage
end Polygon.Transfer.NormalForm.Sectors

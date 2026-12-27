import Polygon.OrbitMobilePhysical
import Polygon.OrbitWordParamConePlanarRoute
import Polygon.OrbitHexWaveSommerfeldMaskWall

/-! # A short ordinary flight cannot be a shielded passage

A single reflection at an open side has a visible image in any local
cone containing the reflection. We keep its actual comparison chart. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate Shear Shear.Billiard Ray
open scoped Classical
variable {R : Body} {L ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
set_option maxHeartbeats 1000000
namespace HexCurve
variable {p q x y v : Plane} {e j : Fin 6} {f g : ℝ → Plane} {a b d t : ℝ}

def VisibleAt (e : Fin 6) (x y : Plane) :=
  ∀ j : Fin 6, e = j ∨ e = j+1 → ∃ k : ℤ,
    visible (readings j x y 0 true) k ∧ (imageWord j true k).reverse = [e]

def Ordinary (x y : Plane) (t : ℝ) :=
  dist x y = t ∨ ∃ (p : Plane) (e : Fin 6), p ∈ edge 0 e ∧ dist p y ≤ t ∧
    dist (reflectSide e 0 y) x = t ∧ VisibleAt e x y

private lemma incidence (h : Regular 6 R) (hp : p ∈ edge 0 e) (he : e = j ∨ e = j+1) :
    ∃ k : ℤ, angleAt (readings j p p 0 true) k = 0 ∧ (imageWord j true k).reverse = [e] := by
  have H := regular (by decide : 3 ≤ 6) h
  have G := (normal_data (by decide : 3 ≤ 6) h).self_of_nhds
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
    exact ⟨0,by simp [angleAt,readings,physicalRays,signedAngle,hz],rfl⟩
  obtain ⟨u,hu,hf,_⟩ := hu.upper G
  erw [map_sub,ha,(G.ends (j+1)).1,sub_self] at hf
  have hz : Sector.azimuth (centerFrame 0 j p) = π-Tail.Fan.delta (0:space 6) j := by
    by_contra hne
    exact (neg_neg_of_pos (mul_pos hu (sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr (lt_of_le_of_ne hθ.2 hne)) (by linarith [hθ.1,(G.gap j).1])))).ne hf.symm
  exact ⟨-1,by norm_num [angleAt,readings,physicalRays,signedAngle,hz]; ring,rfl⟩

lemma visibility_near (h : Regular 6 R) (hp : p ∈ edge 0 e) :
    ∀ᶠ a : Plane × Plane in 𝓝 (p,p), VisibleAt e a.1 a.2 := by
  apply eventually_all.mpr
  intro j
  by_cases he : e = j ∨ e = j+1
  · obtain ⟨k,hk,hw⟩ := incidence h hp he
    have H := regular (by decide : 3 ≤ 6) h
    have hv : centerFrame 0 j p ≠ 0 := frame_nonzero _ _ fun eq =>
      Set.disjoint_left.mp (H.table.noVertex e) hp (eq.symm ▸ H.vertex (j+1))
    have hc : Continuous (centerFrame (0:space 6) j) :=
      (show Isometry (centerFrame (0:space 6) j) from fun a b => by
        rw [edist_dist,edist_dist,centerFrame,Region.frame_dist]).continuous
    let D := fun a : Plane × Plane => (Tail.Fan.delta (0:space 6) j, centerFrame 0 j a.1, centerFrame 0 j a.2)
    have hD : Continuous D := continuous_const.prodMk
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    have ha := (rays_cont true hv hv (Tail.Fan.delta 0 j)).tendsto.comp (hD.tendsto (p,p))
    have ht : Continuous (fun u : Cone.Rays => |angleAt u k|) := by unfold angleAt; fun_prop
    filter_upwards [((ht.tendsto _).comp ha).eventually
      (gt_mem_nhds (show |angleAt (readings j p p 0 true) k| < π by rw [hk,abs_zero];exact pi_pos))]
      with z hz _ using ⟨k,hz,hw⟩
  exact Eventually.of_forall fun _ h' => False.elim (he h')

theorem Ordinary.not_shielded (h : Ordinary x y (elapsed P S i))
    (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hx : x ∈ Y.A.supports (w (previous i))) (hx' : x ∈ interior R.pts)
    (hy : y ∈ Y.A.supports (w i)) (hy' : y ∈ interior R.pts) : ¬ Y.Shielded Z S w i := by
  intro hs
  have hg := (normal_data hn hR).self_of_nhds
  have hv := Y.fine.valid.self_of_nhds
  rw [regular_zero _ hR] at hg hv
  have ht := Y.slot_confined hz (S.label i)
  have hlo : (Y.slotApertures Z S i).lo < elapsed P S i := ht.captures.low
  rcases h with h|⟨p,e,hp,hpy,hd,he⟩
  · exact h.not_lt ((hs.short_ray.self_of_nhds hg x hx hx' y hy hy').trans hlo)
  let j := Y.A.edge (w i)
  have hi : e = j ∨ e = j+1 := by
    by_contra! hh
    have H := regular hn hR
    obtain ⟨Q,hQ,hg'⟩ := hv.2.2 (w i)
    have hpc : dist p (Y.A.c (w i)) < 3*P.radius := by
      have hyc : dist y (Y.A.c (w i)) ≤ P.radius := by
        apply Metric.mem_closedBall.mp
        refine closure_minimal ?_ Metric.isClosed_closedBall hy
        intro u hu
        rw [Metric.mem_closedBall]
        by_contra! h
        have he : {a | ¬ (P.radius < dist a (Y.A.c (w i)) → (Y.A.m (w i)).f a = 0)} ∈ 𝓝 u := by
          filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
            (lt_mem_nhds h),(Y.fine.smooth.smooth _).continuous.continuousAt.eventually
            (isClosed_singleton.isOpen_compl.mem_nhds
              (show (Y.A.m (w i)).f u ∈ ({0}:Set ℂ)ᶜ from hu))] with v hv hz
          exact fun ht => hz (ht hv)
        exact (Measure.measure_pos_of_mem_nhds volume he).ne' (ae_iff.mp (hv.1 _))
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
  obtain ⟨k,hk,hw⟩ := he j hi
  obtain ⟨d,V,hl,hV,hh⟩ := hs
  obtain ⟨_,hm⟩ := (hV true).images
  have ha := (hm _ (hh.self_of_nhds x hx y hy true) k hk).2
  have hq := route_eq hg j (obtuse_zero (by decide) j) hx' hy' hk
  rw [trail,hw] at hq
  exact hd.not_lt (hq.symm.trans_lt ((ha.trans_lt hl).trans hlo))

end HexCurve
end Polygon.Transfer.NormalForm.Sectors

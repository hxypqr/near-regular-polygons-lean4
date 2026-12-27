import Polygon.OrbitRouteMovingMesh

/-! # Single and double time apertures shared by every frozen partition -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Metric Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Layout n} {L ρ ε t : ℝ} {P : Subdivision hn hR L}

theorem EvenFamily.Slack.common {G : EvenFamily hn hR A}
    (hs : G.Slack t) (H : A.Smooth) (ht : 0 < t) (hu : t < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ W : Slab, W.Supported ∧ t-η < W.lo ∧ W.hi < t+η ∧ Confined A ρ t W ∧
      ∀ᶠ z in 𝓝 (0:space n), Confined (G.layout z) ρ t W := by
  obtain ⟨V,_,_,_,hv⟩ := Sectors.narrow H ht hu hη
  obtain ⟨W,hw,hl,hr,h⟩ := hs.narrow ht (show t < 2*ρ by linarith)
    (lt_min hη (sub_pos.mpr hv.captures.high))
  have h₁ := min_le_left η (V.hi-t)
  have h₂ := min_le_right η (V.hi-t)
  have he := h.self_of_nhds
  obtain ⟨d,hd,hh⟩ := hv.reaches
  exact ⟨W,hw,by linarith,by linarith,⟨he.short,he.captures,d,by linarith,hh⟩,h⟩

theorem Fine.mobile_mesh (H : Fine hn hR A P.radius ε) (ht : P.t + P.t < P.radius)
    (hε : 0 < ε) :
    ∃ (W Z : Slab) (hw : W.Supported) (hc : Confined A P.radius P.t W),
      P.t-ε < W.lo ∧ W.hi < P.t+ε ∧ P.t+P.t-ε < Z.lo ∧ Z.hi < P.t+P.t+ε ∧
      Z.Supported ∧ Confined A P.radius (P.t+P.t) Z ∧
      Nonempty (Mobile (P:=P) ⟨A,ε,hε,H,W,hw,hc⟩ Z) := by
  obtain ⟨G,hg,hs⟩ := H.stable_even_family {P.t,P.t+P.t}
  obtain ⟨W,hw,h₁,h₂,hc,hu⟩ := (hs P.t (by simp) P.pos.le).common H.smooth P.pos P.short hε
  obtain ⟨Z,hz,h₃,h₄,hd,hv⟩ := (hs (P.t+P.t) (by simp) (add_pos P.pos P.pos).le).common
    H.smooth (add_pos P.pos P.pos) ht hε
  exact ⟨W,Z,hw,hc,h₁,h₂,h₃,h₄,hz,hd,⟨G,hg,hu,hv⟩⟩

theorem mobile_double_meshes (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab), 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧
        Y.ClearMesh r ∧ Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧ Nonempty (Mobile Y Z) := by
  classical
  obtain ⟨P,hp,hs,ht⟩ := split_double h₅ hn hR hL hδ
  obtain ⟨r,hr,he⟩ := clear_flights (n:=P.n) ht
  refine ⟨P,hp,r,hr,fun η hη => ?_⟩
  let U := fun (_ : Fin (P.n+1) → Fin n) (_ : Unit) => {x | Clear n r (x : Fin (P.n+1) → Plane)}
  have hh := cover_of_exclusion (body hn hR 0) P.t (Flights · P.t ·)
    (fun _ _ hx _ h => not_flights h₅ (normal_data hn hR).self_of_nhds hx h)
    U (fun _ _ => clear_open n r) (fun e x _ _ hf => ⟨(),he e x hf⟩)
  have hu := eventually_lt_nhds (lt_min hη
    (lt_min (show 0 < r/4 by positivity) (P.pos.trans P.short)))
  obtain ⟨ε,hε,hl,h⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((hu.and hh).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hη',he'⟩ := lt_min_iff.mp hl
  obtain ⟨hr',he''⟩ := lt_min_iff.mp he'
  obtain ⟨A,H⟩ := P.fine ε hε he''.le
  obtain ⟨W,Z,hw,hc,h₁,h₂,h₃,h₄,hz,hd,hm⟩ := H.mobile_mesh (P:=P) hs hε
  let Y : Mesh P := ⟨A,ε,hε,H,W,hw,hc⟩
  have hq : Y.ShortPair Z η := ⟨hη',by change _ < W.lo;linarith,by change W.hi < _;linarith,
    by linarith,by linarith⟩
  refine ⟨Y,Z,show 4*ε ≤ r by linarith,hq,?_,hz,hd,hm⟩
  intro w hw' x hx
  obtain ⟨hw',hmiss⟩ := Finset.mem_filter.mp hw'
  have hw'' : Possible A P.t w := by
    have ha := (Finset.mem_filter.mp hw').2
    rw [abs_of_pos P.pos] at ha
    exact ha
  rcases h (A.c ∘ w) (fun i => interior_subset (H.centers _)) (H.walk hw'') (A.edge ∘ w)
      with ⟨j,hj⟩|he
  · exact hj (mem_closedBall.mpr ((dist_pi_le_iff hε.le).mpr fun i =>
      mem_closedBall.mp (H.support _ (hx i))))
  exact (hmiss (Y.exclude h₁ h₂ w he)).elim

end Polygon.Transfer.NormalForm.Sectors


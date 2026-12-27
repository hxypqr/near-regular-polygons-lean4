import Polygon.OrbitWordParamConeJetMoving

/-! # A simultaneous stationary chart about a strict interior visit -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

lemma inside_open {u : Scene} (hu : Inside u) : ∀ᶠ v in 𝓝 u, Inside v := by
  have ht : Continuous (fun p : ℝ × Plane => Tangential.face p.1 p.2) := by
    have hi (a : Fin 2) : Continuous (fun p : ℝ × Plane => p.2 a) :=
      (EuclideanSpace.proj a : Plane →L[ℝ] ℝ).continuous.comp continuous_snd
    exact ((Real.continuous_cos.comp continuous_fst).mul (hi 0)).add ((Real.continuous_sin.comp continuous_fst).mul (hi 1))
  have hm (X : Scene → Plane) (hX : Continuous X) (h : X u ∈ Sector.cone u.1) :
      ∀ᶠ v in 𝓝 u, X v ∈ Sector.cone v.1 := by
    have h₁ : Tangential.face 0 (X u) < 0 := h.1
    have h₂ : Tangential.face u.1 (X u) < 0 := h.2
    have ha := (ht.comp (continuous_const (y:=(0:ℝ)) |>.prodMk hX)).tendsto u
    have hb := (ht.comp (continuous_fst.prodMk hX)).tendsto u
    filter_upwards [ha.eventually (eventually_lt_nhds h₁),
      hb.eventually (eventually_lt_nhds h₂)] with v hv hw using ⟨hv,hw⟩
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hu.1),
    hm _ continuous_snd.fst hu.2.1,hm _ continuous_snd.snd hu.2.2] with v hv ha hb
  exact ⟨hv,ha,hb⟩

theorem siteScene_chart (hn : 3 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : x ∈ interior K.pts) (hy : y ∈ interior K.pts)
    (hl : ∀ b, Legal (readings i x y (0:space N) b).1) :
    let u : SceneDomain N := (0,x,y)
    let T := cornerTime (0:space N) i x y
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ (ρ : ℝ) (V : Bool → Set Rays), 0 < ρ ∧
      (∀ b, StrictBand T d (V b)) ∧
      (∀ v ∈ closedBall u ρ, ContDiffAt ℝ ∞ (siteScene i) v) ∧
      (∀ v ∈ closedBall u ρ, Inside (siteScene i v)) ∧
      (∀ b, MapsTo (reads b ∘ siteScene i) (closedBall u ρ) (V b)) := by
  intro u T
  have hi : Inside (siteScene i u) := siteScene_inside G hx hy
  have hs : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (siteScene i) v := by
    filter_upwards [(continuous_fst.tendsto u).eventually (siteScene_smooth hn i)] with v hv
    exact hv _ _
  have hc := hs.self_of_nhds.continuousAt
  have he (b : Bool) :
      ∀ᶠ d in 𝓝 (0:ℝ), ∃ V ∈ 𝓝 ((reads b ∘ siteScene i) u), StrictBand T d V := by
    have hr := (Sector.azimuth_data hi.1 hi.2.1).1
    have hs' := (Sector.azimuth_data hi.1 hi.2.2).1
    exact strict_band (X:=(reads b ∘ siteScene i) u) (hl b) hr hs' (siteScene_length u)
  filter_upwards [eventually_all.mpr he] with d hd
  choose V hV hv using hd
  have hm (b : Bool) : ∀ᶠ v in 𝓝 u, (reads b ∘ siteScene i) v ∈ V b :=
    ((reads_smooth b hi).continuousAt.comp hc) (hV b)
  obtain ⟨ρ,hρ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hs.and ((hc.eventually (inside_open hi)).and (eventually_all.mpr hm)))
  exact ⟨ρ,V,hρ,hv,fun _ hx => (h hx).1,fun _ hx => (h hx).2.1,
    fun b _ hx => (h hx).2.2 b⟩

end Polygon.Transfer.NormalForm.Sectors

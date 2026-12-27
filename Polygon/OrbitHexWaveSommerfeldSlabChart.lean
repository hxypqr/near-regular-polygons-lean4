import Polygon.OrbitHexWaveSommerfeldWeakBand
import Polygon.OrbitHexWaveSommerfeldMassOperator
import Polygon.OrbitHexWaveSommerfeldPaths

/-! A single physical patch of the smooth slab. The definition uses
only the mask, the Euclidean chart, and the tested sector kernels. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Set MeasureTheory Tail Tail.Fan Transfer NormalForm.Cone OrbitMark OrbitFactor

namespace Region

def slabScalar (W : Slab) (C : Cutoff) (h t δ : ℝ) (T : Plane → Plane)
    (m : FilterMask) (v g : Ambient) : ℂ :=
  (2*π*h)⁻¹ • ∫ p, weakBand W C h t δ T m v g p

def slab (W : Slab) (C : Cutoff) (h t δ : ℝ) (T : Plane → Plane) (m : FilterMask) :=
  realize (slabScalar W C h t δ T m)

theorem slab_eq {K : Body} {p : space 6} (N : Tail.Fan.NormalData K p)
    {m : FilterMask} {c : Plane} {r h : ℝ} (hm : m.InBall c r) (hr : 0 < r)
    (W : Slab) {C : Cutoff} (hc : Away C) (hh : 0 < h) (t : ℝ) (i : Fin 6) :
    slab W C h t (delta p i) (chart p i) m =
      (sector (displaced p) i).smoothWindow hm hr W hc h t := by
  apply Represents.realized
  intro v g hg
  exact ((sector (displaced p) i).weak_band (N.order.gap i) (preserving (chart p i))
    (fun a x y => by rw [sector_kernel N,chart_apply,chart_apply]) hm hr W hc hh t v g hg).2

lemma smooth_match (S : Region) (K : Body)
    {m : FilterMask} {c : Plane} {r : ℝ} (hm : m.InBall c r) (hr : 0 < r)
    (W : Slab) {C : Cutoff} (hc : Away C) (h t : ℝ)
    (he : ∀ u ∈ Ioc W.lo W.hi,
      S.wave m u = padded K (doubleCos K u) * m.multiplier) :
    S.smoothWindow hm hr W hc h t = padded K (Window.smooth K W hc h t) * m.multiplier := by
  ext1 v
  let y := (Spectral.closed K).orthogonalProjectionOnto (m.multiplier v)
  change S.smoothWindow hm hr W hc h t v =
    (Spectral.closed K).subtypeL (Window.smooth K W hc h t y)
  rw [smoothWindow,filtered_apply,Window.smooth,Window.filtered_apply,
    ← (Spectral.closed K).subtypeL.integral_comp_comm
      (Window.filtered_integrable K (Window.envelope_integrable W hc h t) h t y)]
  apply integral_congr_ae
  filter_upwards with τ
  rw [map_smul]
  by_cases hu : t+2*π*h*τ ∈ Ioc W.lo W.hi
  · rw [he _ hu]
    rfl
  · have hz : Window.envelope W hc h t τ = 0 := by
      rw [Window.envelope,Window.gate,indicator_of_notMem hu,mul_zero]
    rw [hz]
    exact (zero_smul ℂ _).trans (zero_smul ℂ _).symm

end Region

namespace Charts
variable {K : Body} {p : space 6} {h ρ t : ℝ} {A : Layout} {C : Cutoff}

def Layout.slab (A : Layout) (p : space 6) (W : Slab) (C : Cutoff) (h t : ℝ)
    (i : Fin A.count) : Operators Ambient :=
  Region.slab W C h t (delta p (A.edge i)) (Region.chart p (A.edge i)) (A.m i)

theorem Layout.Valid.slab_eq (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) {W : Slab} (hw : W.hi < 2*ρ)
    (hc : Away C) (hh : 0 < h) (t : ℝ) (i : Fin A.count) :
    A.slab p W C h t i = padded K (Window.smooth K W hc h t) * (A.m i).multiplier := by
  have hρ : 0 < ρ := by linarith [W.ordered,W.pos]
  rw [Layout.slab,Region.slab_eq N (H.1 i) hρ W hc hh t]
  apply Region.smooth_match
  intro u hu
  obtain ⟨Q,hQ,hg⟩ := H.2.2 i
  have he : ρ + |u| < 3*ρ := by
    rw [abs_of_pos (W.pos.trans hu.1)]
    linarith [hu.2]
  rw [(Region.sector_near hQ).wave (H.1 i) hρ he]
  exact (hg.padded_cosine (H.1 i) hρ he).symm

end Charts
end Polygon.Hexagon.Packet.Spectral


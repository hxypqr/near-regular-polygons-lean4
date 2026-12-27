import Polygon.OrbitSpatialCoherentSupport
import Polygon.OrbitSpatialCoherentZoom
import Polygon.OrbitHexWaveSommerfeldMaskBall

/-! # Actual tilted packet, spatial and angular rejection, and radial half-wave pairing -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open OrbitMark Tail Tail.Fan Shear.Billiard.Angular CutOrder
open scoped ContDiff
variable {n : ℕ} [NeZero n] {r R b D : ℝ}

def SymbolAt (f : Plane → ℂ) (d : ℕ) (L : ℝ) (U : Set Plane) :=
  ∀ p ∈ U, ContDiffAt ℝ ∞ f p ∧ ∀ k ≤ d, ‖iteratedFDeriv ℝ k f p‖ ≤ L

def Profile.tested (G : Profile) (h : ℝ) (hh : 0 < h) (x ξ : Plane)
    (K : Body) (F u : FilterMask) (y : Plane) (κ : ℝ) (f : Plane → ℂ) :=
  ∫ p in interior K.pts, f p * Hexagon.Packet.phase ((-κ)*dist p y/h) *
    reject F u ((G.dilate hh).scaled h x ξ) p

set_option maxHeartbeats 700000 in
theorem Profile.tested_rapid (G : Profile)
    (hg : Function.support G.g ⊆ Metric.ball 0 1)
    (m : ℕ) (hr : 0 < r) (hR : 0 < R) (hb : 0 < b) (hd : b ≤ D) (hD : D ≤ R) (q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
    ∀ {z : space n} {K : Body} {i : Fin n} {ρ t : ℝ} {u : FilterMask}
      {A : Layout n} {B : ℝ} {J : ℕ → ℝ},
    A.Smooth → Shear.Billiard.Angular.Screen z i B (h^angleExponent m) J u →
    ∀ j : Fin A.count, BandCases z K i ρ (h^angleExponent m) t h u (A.supports j) →
    ∀ x ξ : Plane, ∀ M : ℝ, 0 ≤ M →
    BallJets (G.interiorEnvelope x h (A.m j) u K) d M →
    (G.interiorEnvelope x h (A.m j) u K ≠ 0 →
      dist x (point (i+1) z) ∈ Icc r R ∧ ∀ y ∈ disk, x+√h • y ∈ interior K.pts) →
    (∀ κ ∈ Icc b D, ∀ (f : Plane → ℂ) (L : ℝ), 0 ≤ L →
      SymbolAt f d L (A.supports j ∩ interior K.pts) →
      ‖G.tested h hh x ξ K (A.m j) u (point (i+1) z) κ f‖ ≤ C*L*M*h^q*weight ξ) ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*D ∧ Transport z K (ρ/2) (h^angleExponent m) t x ξ) := by
  obtain ⟨d,C,hC,he⟩ := band_rapid (n:=n) m (half_pos hr) (show 0 < R+1 by positivity)
    hb hd (hD.trans (by linarith)) 0 q
  have hl : ∀ᶠ h in 𝓝[>] (0:ℝ), √h < min (r/2) 1 :=
    (Real.continuous_sqrt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by rw [Real.sqrt_zero]; positivity))
  refine ⟨d,C*2^d,by positivity,?_⟩
  filter_upwards [he,hl] with h ha h₀ hh z K i ρ t u A B J hs H j hj x ξ M hm hw hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₀
  rcases ha hj x ξ with he'|he'
  · left
    intro κ hk f L hL hf
    rw [tested,G.radial_interior x ξ hh hs H j K _ _ f,norm_mul,norm_mul,
      norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    apply (mul_le_of_le_one_left (norm_nonneg _) h₂.le).trans
    rw [mul_assoc C, mul_assoc C]
    refine he' κ hk _ _ (by positivity) ?_ ?_
    · rw [Real.rpow_zero,mul_one]
      have hu : h ≤ 1 := Real.sqrt_le_one.mp h₂.le
      apply hw.zoom_mul x ⟨hh,hu⟩ hL hm
      intro y hy
      have hn : G.interiorEnvelope x h (A.m j) u K ≠ 0 := by
        intro hz
        rw [hz,tsupport_zero] at hy
        exact hy
      exact hf _ ⟨G.rejected_support x hg H j hy,(hv hn).2 y (hw.supported hy)⟩
    intro hn
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
    have hne : G.interiorEnvelope x h (A.m j) u K y ≠ 0 := by
      intro hz
      exact hy (by simp [hz])
    obtain ⟨hp,hk',hu,hx⟩ := G.rejected_point x hg H j hne
    have hn' : G.interiorEnvelope x h (A.m j) u K ≠ 0 :=
      fun h' => hne (congrFun h' y)
    refine ⟨_,hp,interior_subset hk',hu,hx,?_⟩
    rw [dist_eq_norm]
    exact center_radius (hv hn').1 ((dist_comm ..).le.trans hx) h₁.le h₂.le
  exact Or.inr he'

end Polygon.Transfer.NormalForm.Sectors.Coherent

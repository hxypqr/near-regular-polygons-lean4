import Polygon.OrbitSpatialWaveTubeTail
import Polygon.OrbitSpatialWaveTubeDifference

/-! # Velocity tails for a travelling wave packet
Use the wave equation on an interval of length h. The center of the
packet moves by at most h during this interval. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b R : ℝ}

def SpatialTails (r R : ℝ) (F : ∀ h : ℝ, 0 < h → Plane → Plane → Data) :=
  ∀ T : ℝ, ∀ m k : ℕ, ∀ {b : ℝ}, 0 < b → ∀ q : ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      ‖iteratedFDeriv ℝ k ((F h hh x ξ).field t) p‖ ≤ C*h^q

variable {F : ∀ h : ℝ, 0 < h → Plane → Plane → Data}

theorem seed_tails (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane,ℂ)) :
    SpatialTails r R (fun _ hh => seed hr g hh) := by
  intro T m k b hb q
  exact seed_spatial hr R T g m k hb q

theorem SpatialTails.velocity (H : SpatialTails r R F) (hr : 0 < r) (T : ℝ)
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      ‖(F h hh x ξ).dt.field t p‖ ≤ C*h^q := by
  obtain ⟨A,hA,ha⟩ := H (T+1) m 0 (half_pos hb) (q+1)
  obtain ⟨B,hB,hb'⟩ := H (T+1) m 2 (half_pos hb) q
  refine ⟨2*A+2*B,by positivity,?_⟩
  filter_upwards [ha,hb',tube_scales m (half_pos hb),scales hr]
    with h h₁ h₂ h₃ h₄ hh x ξ hξ t ht p hp
  let d := F h hh x ξ
  have hu := h₄.2.1
  have good (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      |s| ≤ T+1 ∧ b/2*h^angleExponent m ≤ dist p (center x ξ s) := by
    have hn : |t-s| ≤ h := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]
      linarith [hs.2]
    have he := (drift_dist x ξ t s).trans hn
    constructor
    · rw [abs_le] at ht ⊢
      constructor <;> linarith [hs.1,hs.2]
    rw [dist_comm] at he
    linarith only [h₃.1,he,hp,dist_triangle p (center x ξ s) (center x ξ t)]
  have hfield (s : ℝ) (hs : s ∈ Icc t (t+h)) : ‖d.field s p‖ ≤ A*h^(q+1) := by
    simpa only [norm_iteratedFDeriv_zero] using!
      h₁ hh x ξ hξ s (good s hs).1 p (good s hs).2
  have hl (s : ℝ) (hs : s ∈ Icc t (t+h)) : ‖lapC (d.field s) p‖ ≤ 2 * (B*h^q) :=
    (lap_bound (d.smooth s) _).trans (mul_le_mul_of_nonneg_left
      (h₂ hh x ξ hξ s (good s hs).1 p (good s hs).2) (by norm_num))
  have hg := velocity_difference (f:=fun s => d.field s p) (g:=fun s => d.dt.field s p)
    (l:=fun s => lapC (d.field s) p)
    (fun s => (d.wave_equation p s).1) (fun s => (d.wave_equation p s).2) hh
    (hfield _ (left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)))
    (hfield _ (right_mem_Icc.mpr (le_add_of_nonneg_right hh.le))) hl
  apply le_of_mul_le_mul_left _ hh
  refine hg.trans ?_
  rw [Real.rpow_add hh,Real.rpow_one]
  linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (B*h^q)*h) hu]

theorem SpatialTails.decay (H : SpatialTails r R F) (hr : 0 < r) (T : ℝ)
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      let d := F h hh x ξ
      ‖d.field t p‖ + ‖d.dt.field t p‖ + ‖fderiv ℝ (d.field t) p‖ ≤ C*h^q := by
  obtain ⟨A,hA,ha⟩ := H T m 0 hb q
  obtain ⟨B,hB,hb'⟩ := H.velocity hr T m hb q
  obtain ⟨C,hC,hc⟩ := H T m 1 hb q
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [ha,hb',hc] with h h₁ h₂ h₃ hh x ξ hξ t ht p hp
  rw [add_mul,add_mul]
  have hu := h₁ hh x ξ hξ t ht p hp
  have hv := h₃ hh x ξ hξ t ht p hp
  rw [norm_iteratedFDeriv_zero] at hu
  rw [norm_iteratedFDeriv_one] at hv
  exact add_le_add (add_le_add hu (h₂ hh x ξ hξ t ht p hp)) hv
theorem seed_velocity (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      ‖(seed hr g hh x ξ).dt.field t p‖ ≤ C*h^q :=
  (seed_tails hr R g).velocity hr T m hb q
theorem seed_decay (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      let d := seed hr g hh x ξ
      ‖d.field t p‖ + ‖d.dt.field t p‖ + ‖fderiv ℝ (d.field t) p‖ ≤ C*h^q :=
  (seed_tails hr R g).decay hr T m hb q

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving


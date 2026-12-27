import Polygon.OrbitHexWaveBandEstimate
import Polygon.TailArcArea

/-! Operator-level smoothing errors on the moving Dirichlet mass
spaces have uniformly controlled band traces. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology Tail Transfer OrbitMark OrbitFactor Metric

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {x : space 6} {f : ℝ → ℝ → ℂ}

def moving (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) (h s : ℝ) :=
  body hn hR (h • s • x)

lemma uniform_slope (hn : 3 ≤ 6) (hR : Regular 6 R) (x : space 6) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      σ ≤ spectralSlope (moving hn hR x h s) := by
  let z := fun t : ℝ => spectralSlope (body hn hR (t • x))
  have hz : ContinuousAt z 0 := by
    have hu : ContinuousAt (fun t : ℝ => area (body hn hR (t • x))) 0 :=
      (area_path_smooth hn hR x).continuousAt
    exact continuousAt_const.div (continuousAt_const.mul hu)
      (mul_ne_zero (by norm_num) (area_pos _).ne')
  have hp : 0 < z 0 := spectralSlope_pos _
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hz.eventually
    (eventually_gt_nhds (show z 0/2 < z 0 by linarith)))
  refine ⟨z 0/2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hd).filter_mono
    nhdsWithin_le_nhds] with h hh hu s hs
  change 0 < h at hh
  have hlt : h*s ∈ ball (0:ℝ) d := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hh.le hs.1)]
    exact (mul_le_of_le_one_right hh.le hs.2).trans_lt hu
  rw [moving,smul_smul]
  exact (show z 0/2 < z (h*s) from hD hlt).le

def Residual (hn : 3 ≤ 6) (hR : Regular 6 R) (C : Cutoff) (x : space 6)
    (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∃ A : Operators (Mass (moving hn hR x h s)),
      ‖A‖ ≤ M*h^3 ∧ f h s = bandTrace _ C h A

theorem Residual.rate (H : Residual hn hR C x f) : Rate 1 f := by
  obtain ⟨M,hM⟩ := H
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨B,hB⟩ := C.band.compact.isCompact.bddAbove
  have hb (r) (hr : C.band.weight r ≠ 0) : r ≤ B := hB (subset_tsupport _ hr)
  refine ⟨B^2 * M * (chiBound C).choose / σ,?_⟩
  filter_upwards [hM,hK,self_mem_nhdsWithin] with h ha hs hh s hs'
  change 0 < h at hh
  obtain ⟨A,hA,he⟩ := ha s hs'
  rw [he,Real.rpow_one]
  refine (bandTrace_bound hh hσ (hs s hs') hb A).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hA (chiBound C).choose_spec.1)
      (by positivity : 0 ≤ B^2/(σ*h^2))).trans (le_of_eq ?_)
  field_simp

end Polygon.Hexagon.Packet.Spectral

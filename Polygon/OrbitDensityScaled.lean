import Polygon.OrbitHexWaveGeneral
import Polygon.OrbitHexWaveLocal

/-! # Rescaling all marked circuits by a common real constant

Normalization is chosen independently at each physical observation.
The estimate for the original spectral trace remains unchanged. -/
noncomputable section
namespace Polygon.Transfer.CircuitFamily
open Real Filter Topology OrbitMark Hexagon.Packet RealBand Finset

variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    (B : CircuitFamily n r k) (C : Cutoff)

def ScaledApproximation (hn : 3 ≤ n) (hR : Regular n R) (a : ℝ) : Prop :=
  ∀ x : space n, Rate ((r:ℝ)/2-3/4) (fun h s =>
    B.unscaled C hn hR h (s • x) - h^((r:ℝ)/2-1) • (a • B.geometric C h (s • x)))

def weightedPaths (hn : 3 ≤ n) (a : ℝ) : Paths n k :=
  { B.paths hn with W := a • B.W }

variable {B C} {a : ℝ}

theorem ScaledApproximation.stationary (H : B.ScaledApproximation C hn hR a) (hc : Away C)
    (d : ℕ) (x : space n) :
    Wave.Small (fun h => B.bandTrace hn hR C d h ∘ Wave.line x - a • B.leading C d x h) := by
  obtain ⟨b,_,hb⟩ := reweight B.order hc
  obtain ⟨A,hA⟩ := H x
  let P := channel r d B.L
  refine ⟨‖P‖*A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  have he : h^(1-(r:ℝ)/2) * h^((r:ℝ)/2-1) = 1 := by
    rw [← Real.rpow_add hh,show 1-(r:ℝ)/2 + (r/2-1) = 0 by ring,Real.rpow_zero]
  have hl : h^(1-(r:ℝ)/2) * P (h^((r:ℝ)/2-1) • (a • B.geometric C h (s • x))) =
      a * B.leading C d x h s := by
    rw [map_smul,smul_eq_mul,← mul_assoc,he,one_mul]
    rw [map_smul, smul_eq_mul]
    exact congrArg (a * ·) (B.channel_geometric C d x h s)
  have hu : sum3 hn hR b B.L h (s • x) = B.unscaled C hn hR h (s • x) := by
    simp only [sum3,kernel,hb,unscaled]
  change ‖C.trace hn hR r d B.L (normalize r B.L) (correction r) h (s • x) -
    a * B.leading C d x h s‖ ≤ _
  rw [to_band hn hR C B.L b r d hb hh,hu,← hl]
  change ‖h^(1-(r:ℝ)/2) * P _ - h^(1-(r:ℝ)/2) * P _‖ ≤ _
  rw [← mul_sub,← map_sub,norm_mul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ha s hs) (norm_nonneg _))) (by positivity)).trans ?_
  rw [show (1:ℝ)/4 = 1-r/2+(r/2-3/4) by ring,Real.rpow_add hh]
  exact le_of_eq (by ring)

def ScaledApproximation.localized (H : B.ScaledApproximation C hn hR a)
    (hc : Away C) (d : ℕ) : Localized hn hR d (B.weightedPaths hn a) where
  cut := C
  amp := normalize r B.L
  phase := correction r
  loss := B.loss hn hR hc d
  stationary x := by
    have hh := H.stationary hc d x
    have h : ∀ h, a • B.leading C d x h = travelling C.band d (B.weightedPaths hn a).W
        (B.weightedPaths hn a).length (B.weightedPaths hn a).L x h := by
      intro h
      funext s
      rw [B.leading_eq]
      simp only [Pi.smul_apply,smul_eq_mul,travelling,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    simp_rw [h] at hh
    exact hh

theorem ScaledApproximation.process (H : B.ScaledApproximation C hn hR a)
    (hc : Away C) (ha : a ≠ 0) (d : ℕ) :
    Process hn hR d (Wave.moment B.W B.first d) := by
  have h := Process.cycle _ (H.localized hc d)
  have he : Wave.moment (B.weightedPaths hn a).W (B.weightedPaths hn a).variation d =
      a • Wave.moment B.W B.first d := by
    funext x
    simp only [Wave.moment,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [he] at h
  simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using Process.scale a⁻¹ h

end Polygon.Transfer.CircuitFamily

import Polygon.OrbitHexWaveGeneral

/-! # Passing from the frozen critical phase to the actual moving lengths -/
noncomputable section
namespace Polygon.Transfer.CircuitFamily
open Real Filter Topology OrbitMark Hexagon.Packet
variable {n r k : ℕ} [NeZero n] [NeZero r] (B : CircuitFamily n r k) (C : Cutoff)

def frozen (y : space n) :=
  scalar r B.L * ∑ i, B.W i • profile C (B.first i y)

private lemma quadratures (z : ℂ) :
    ‖z‖ ≤ ‖observe (-((0:ℕ):ℝ)*(π/2)) z‖ + ‖observe (-((1:ℕ):ℝ)*(π/2)) z‖ := by
  have hi : phase (-((1:ℕ):ℝ)*(π/2)) = -Complex.I := by
    rw [phase]
    norm_num [Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  change ‖z‖ ≤ ‖(phase (-((0:ℕ):ℝ)*(π/2)) * z).re‖ + ‖(phase (-((1:ℕ):ℝ)*(π/2)) * z).re‖
  rw [hi]
  simpa [phase] using Complex.norm_le_abs_re_add_abs_im z

theorem frozen_error (hn : 3 ≤ n) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => h^((r:ℝ)/2-1) • B.frozen C (s • x) -
      h^((r:ℝ)/2-1) • B.geometric C h (s • x)) := by
  let Z := fun h s : ℝ => (∑ i, B.W i • profile C ((B.length i (h • s • x) - B.L)/h)) -
    ∑ i, B.W i • profile C (B.first i (s • x))
  have hm (d : ℕ) : Wave.Small (fun h s => observe (-(d:ℝ)*(π/2)) (Z h s)) := by
    have hp := linearize C.band d B.W B.first B.length B.L x (fun i => by
      simpa only [mul_smul,map_smul,smul_eq_mul] using!
        quadratic ((B.paths hn).regular i x) (L := B.L)
          (by rw [zero_smul]; exact (B.paths hn).reference i) (B.lengths hn i x))
    change Wave.Small (fun h s => travelling C.band d B.W B.length B.L x h s - Wave.modelLine B.W B.first C.band d x s) at hp
    simpa only [Z,map_sub,map_sum,map_smul,observe_profile,smul_eq_mul,
      travelling,Wave.modelLine,Wave.model,Pi.sub_apply] using hp
  obtain ⟨A,hA⟩ := hm 0
  obtain ⟨D,hD⟩ := hm 1
  refine ⟨‖scalar r B.L‖ * (A+D),?_⟩
  filter_upwards [hA,hD,self_mem_nhdsWithin] with h ha hd (hh : 0 < h) s hs
  have ht := (quadratures (Z h s)).trans (add_le_add (ha s hs) (hd s hs))
  rw [← add_mul] at ht
  rw [norm_sub_rev,← smul_sub,geometric,frozen,← mul_sub,norm_smul,norm_mul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    (by positivity)).trans_eq ?_
  rw [show (r:ℝ)/2-3/4 = r/2-1+1/4 by ring,Real.rpow_add hh]
  ring

end Polygon.Transfer.CircuitFamily

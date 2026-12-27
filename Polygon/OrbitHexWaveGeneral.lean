import Polygon.OrbitHexWaveGeneralLoss

/-! Arbitrary n, r ≥ 3. One unnormalised complex expansion of the
actual trace, independent of the degree, supplies every wave leaf. -/
noncomputable section
namespace Polygon.Transfer.CircuitFamily
open Real Filter Topology OrbitMark Hexagon.Packet RealBand Finset

variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    (B : CircuitFamily n r k) (C : Cutoff)

def unscaled (hn : 3 ≤ n) (hR : Regular n R) (h : ℝ) (x : space n) : ℂ :=
  ∑' j, C.chi r (h * √(roots hn hR j (h • x))) •
    phase (-B.L * √(roots hn hR j (h • x)))

def scalar (r : ℕ) (L : ℝ) : ℂ :=
  ((2*π)^((r:ℝ)/2-1) * L) • phase ((r:ℝ)*π/4)

def geometric (h : ℝ) (x : space n) : ℂ :=
  scalar r B.L * ∑ i, B.W i • profile C ((B.length i (h • x) - B.L)/h)

def Approximation (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ x : space n, ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ‖B.unscaled C hn hR h (s • x) -
      h ^ ((r:ℝ)/2-1) • B.geometric C h (s • x)‖ ≤ A*h^((r:ℝ)/2-3/4)

lemma channel_scalar (r d : ℕ) {L : ℝ} (hL : 0 < L) (z : ℂ) :
    channel r d L (scalar r L * z) = observe (-(d:ℝ)*(π/2)) z := by
  let a := (2*π)^((r:ℝ)/2-1) * L
  have ha : a ≠ 0 := by unfold a;positivity
  rw [channel,_root_.smul_apply,scalar,smul_mul_assoc,map_smul,smul_eq_mul,smul_eq_mul]
  change a⁻¹ * (a * _) = _
  rw [inv_mul_cancel_left₀ ha]
  change (phase (correction r - (d:ℝ)*(π/2)) * (phase ((r:ℝ)*π/4) * z)).re = _
  rw [← mul_assoc,← phase_add,show correction r - (d:ℝ)*(π/2) + r*π/4 =
    -(d:ℝ)*(π/2) by unfold correction;ring]
  rfl

lemma channel_geometric (d : ℕ) (x : space n) (h s : ℝ) :
    channel r d B.L (B.geometric C h (s • x)) = B.leading C d x h s := by
  rw [geometric,channel_scalar r d B.pos,map_sum,leading_eq,travelling]
  apply sum_congr rfl
  intro i _
  rw [map_smul,observe_profile,smul_eq_mul]
  rfl

variable {B C}

theorem Approximation.stationary (H : B.Approximation C hn hR) (hc : Away C)
    (d : ℕ) (x : space n) :
    Wave.Small (fun h => B.bandTrace hn hR C d h ∘ Wave.line x - B.leading C d x h) := by
  obtain ⟨b,_,hb⟩ := reweight B.order hc
  obtain ⟨A,hA⟩ := H x
  let P := channel r d B.L
  refine ⟨‖P‖*A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with h ha hh s hs
  change 0 < h at hh
  have he : h^(1-(r:ℝ)/2) * h^((r:ℝ)/2-1) = 1 := by
    rw [← Real.rpow_add hh,show 1-(r:ℝ)/2 + (r/2-1) = 0 by ring,Real.rpow_zero]
  have hl : h^(1-(r:ℝ)/2) * P (h^((r:ℝ)/2-1) • B.geometric C h (s • x)) =
      B.leading C d x h s := by
    rw [map_smul,smul_eq_mul,← mul_assoc,he,one_mul]
    exact B.channel_geometric C d x h s
  have hu : sum3 hn hR b B.L h (s • x) = B.unscaled C hn hR h (s • x) := by
    simp only [sum3,kernel,hb,unscaled]
  change ‖C.trace hn hR r d B.L (normalize r B.L) (correction r) h (s • x) -
    B.leading C d x h s‖ ≤ _
  rw [to_band hn hR C B.L b r d hb hh,hu,← hl]
  change ‖h^(1-(r:ℝ)/2) * P _ - h^(1-(r:ℝ)/2) * P _‖ ≤ _
  rw [← mul_sub,← map_sub,norm_mul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ha s hs) (norm_nonneg _))) (by positivity)).trans ?_
  rw [show (1:ℝ)/4 = 1-r/2+(r/2-3/4) by ring,Real.rpow_add hh]
  exact le_of_eq (by ring)

theorem Approximation.bounds (H : B.Approximation C hn hR) (hc : Away C) (d : ℕ) :
    B.Bounds hn hR C d := B.bounds_of_stationary hc d (H.stationary hc d)

theorem Approximation.word (H : B.Approximation C hn hR) (hc : Away C) (d : ℕ) :
    WordProof hn hR d (Wave.moment B.W B.first d) :=
  .cycle B C (H.bounds hc d)

end Polygon.Transfer.CircuitFamily

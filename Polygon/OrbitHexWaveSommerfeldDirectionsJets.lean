import Polygon.OrbitHexWaveSommerfeldDirectionsChart
import Polygon.OrbitHexWaveSommerfeldDirections

/-! Uniform estimates for spatial derivatives in the cone. The constants
are unchanged by translations or orthogonal changes of frame. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral OrbitMark OrbitFactor
open scoped ContDiff
variable {n J : ℕ} [NeZero n] {a b : ℝ} {S : Finset ℝ}

variable {r R δ : ℝ} {x : Plane}

lemma branch_jet_bound (hr : 0 < r) (R : ℝ) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ x : Plane,
      x 0 ≤ 0 → r ≤ ‖x‖ → ‖x‖ ≤ R → ‖iteratedFDeriv ℝ j branch x‖ ≤ D^j := by
  let U := closedBall (0:Plane) R ∩ {x : Plane | x 0 ≤ 0} ∩ {x : Plane | r ≤ ‖x‖}
  have hU : IsCompact U := ((isCompact_closedBall ..).inter_right
    (isClosed_le (by fun_prop) continuous_const)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hj (j : Fin (k+1)) : ContinuousOn (iteratedFDeriv ℝ j.val branch) U := by
    intro y hy
    have hy' : y ∈ polarDomain := lt_of_le_of_lt hy.1.2 (hr.trans_le hy.2)
    exact ((branch_smooth hy').continuousAt_iteratedFDeriv (k:=j.val) (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  choose C hC using fun j => hU.exists_bound_of_continuousOn (hj j)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  have h₁ := le_max_left (1:ℝ) B
  refine ⟨_,h₁,fun j hj hk x hx hd he => ?_⟩
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hk⟩
  have hy : x ∈ U := ⟨⟨by simpa [mem_closedBall] using he,hx⟩,hd⟩
  exact (hC i x hy).trans (((hB (Set.mem_range_self i)).trans (le_max_right 1 B)).trans
    (by simpa using pow_le_pow_right₀ h₁ hj))

lemma branch_mask_bound (hr : 0 < r) (R : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ f, Strict.Uniform a B f → ∀ x : Plane,
      x 0 ≤ 0 → r ≤ ‖x‖ → ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (f ∘ branch) x‖ ≤ C * (a⁻¹)^k := by
  obtain ⟨D,hD,hd⟩ := branch_jet_bound hr R k
  have hD' : 0 < D := zero_lt_one.trans_le hD
  refine ⟨k.factorial * |B k| * D^k,by positivity,fun a ha f hu x hx h₀ h₁ => ?_⟩
  have hB := hu.large k
  have hp : x ∈ polarDomain := hx.trans_lt (hr.trans_le h₀)
  have hb : ContDiffOn ℝ ∞ branch polarDomain :=
    fun _ hy => (branch_smooth hy).contDiffWithinAt
  rw [←iteratedFDerivWithin_of_isOpen k open_polar hp]
  refine (norm_iteratedFDerivWithin_comp_le
    (C:=B k*(a⁻¹)^k) (D:=D) hu.smooth.contDiffOn hb
    (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_univ open_polar.uniqueDiffOn (mapsTo_univ ..) hp ?_ ?_).trans (le_of_eq ?_)
  · intro j hj
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hu.jets k j hj _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_inv₀ ha.1 |>.mpr ha.2) hj)
        (zero_le_one.trans hB))
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen j open_polar hp]
    exact hd j hj hj' _ hx h₀ h₁
  rw [abs_of_nonneg (zero_le_one.trans hB)]
  ring

end Polygon.Transfer.NormalForm.Sectors.Annulus


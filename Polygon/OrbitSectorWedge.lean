import Polygon.OrbitSectorSeries
import Polygon.OrbitSectorPointwise
import Polygon.OrbitSectorWedgeCoords
import Polygon.BridgeFourJoint

/-! # The positive-height wedge formula

The only probability identification required here is the passage from
the radial bridge to two ordinary correlated bridge maxima. All factors
in the angular series and the change of physical units are explicit.
-/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Hinge.Tent
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {δ r a : ℝ}

lemma wedge_coefficient (hd : δ ∈ Ioo 0 π) (hr : 0 < r) (n : ℕ) :
    (∑' k, Wedge.coefficient (Angles.ratio δ) r (n+1) k) =
      (↑(n+1:ℕ):ℝ)^2 * Angle.bessel (Angle.order (Angles.ratio δ) n) (r^2/2) := by
  have h := bessel_series (Angle.order_one (Angle.ratio_one hd) n)
    (by positivity : 0 < r^2/2)
  apply HasSum.tsum_eq
  apply (h.mul_left ((↑(n+1:ℕ):ℝ)^2)).congr_fun
  intro k
  rw [Wedge.coefficient,Angle.order,Nat.cast_succ,mul_comm (Angles.ratio δ),
    show r^2/2/2 = r^2/4 by ring]
  ring

lemma ratio_opening (δ : ℝ) : Angles.ratio δ = π/(π-δ) := by
  rw [Angles.ratio,show 1-δ/π = (π-δ)/π by field_simp,inv_div]

theorem wedge_diagonal (hd : δ ∈ Ioo 0 π) (hr : 0 < r) (ha : a ∈ Ioo 0 (π-δ)) :
    Angle.survivor δ 0 (Angle.distances δ (a,r^2/2)) =
      Wedge.diagonal (Angles.ratio δ) r a := by
  let F (m : ℕ) := 4 * Angles.ratio δ * exp (-(r^2/2)) *
    (Wedge.angular (Angles.ratio δ) a m * ∑' k, Wedge.coefficient (Angles.ratio δ) r m k)
  have hs : HasSum (fun n => F (n+1))
      (Angle.survivor δ 0 (Angle.distances δ (a,r^2/2))) := by
    apply (diagonal_series hd (by positivity : 0 < r^2/2) ha).congr_fun
    intro n
    unfold F
    rw [wedge_coefficient hd hr,Angle.mode,Wedge.angular,Angle.order,Nat.cast_succ,
      mul_comm (Angles.ratio δ) ((n:ℝ)+1),ratio_opening δ]
    have hp := sub_pos.mpr hd.2
    field_simp
  have hz : F 0 = 0 := by simp [F,Wedge.angular]
  have he := (hasSum_nat_add_iff (f:=F) 1).mp hs
  rw [Finset.sum_range_one,hz,add_zero] at he
  rw [← he.tsum_eq,Wedge.diagonal,← tsum_mul_left]

lemma wedge_probability (hd : δ ∈ Ioo 0 π) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Angle.survivor δ 0 (ε, sin δ * (x/sqrt 2) + cos δ * ε) =
        Wedge.diagonal (Angles.ratio δ) (Wedge.polar x (sqrt 2*ε)) (arctan ((sqrt 2*ε)/x)) := by
  filter_upwards [wedge_angle hd hx] with ε hε
  rw [← wedge_coordinates δ hx ε]
  exact wedge_diagonal hd (by unfold Wedge.polar; positivity) hε

theorem wedge_formula {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (h : ∀ x : ℝ, 0 < x → x ≤ 1/2 → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Wedge.probability (FourBridge.joint n) x ε * (1-exp (-((sqrt 2*ε)^2))) =
        Angle.survivor (turn n) 0 (ε, sin (turn n) * (x/sqrt 2) + cos (turn n) * ε)) :
    Wedge.Formula (FourBridge.joint n) ((n:ℝ)/(n-2:ℝ)) := by
  rw [← turn_ratio hn]
  intro x hx hx'
  filter_upwards [h x hx hx',wedge_probability (turn_mem hn) hx] with ε h₁ h₂ using h₁.trans h₂

end CornerRate.Sector
end Polygon

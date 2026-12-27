import Polygon.BridgeCornerDerivative
import Polygon.CapacityCornerCenter
import Polygon.BridgeTraceData

/-! # Radial and inward directions in the actual regular polygon -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology Contact Tangential

variable {n : ℕ} [NeZero n] {K : Body} {ρ : ℝ}

abbrev RegularModel (n : ℕ) [NeZero n] (K : Body) (ρ : ℝ) :=
  Corner.Model K (normal n) (fun _ => apothem n) (vertex n) ρ

lemma regular_sector (hn : 3 ≤ n) (hK : Regular n K) (j : ℕ) :
    ∃ ρ : ℝ, RegularModel n K ρ ∧ eigen K j * ρ^2 ≤ 1 := by
  obtain ⟨r,hr,hm⟩ := Corner.regular_margin hn
  have ht : Tendsto (fun s : ℝ => eigen K j * s^2) (𝓝[>] 0) (𝓝 0) := by
    have hI : Tendsto (fun s => s) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hI.pow 2).const_mul (eigen K j)
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨s,hs,hb⟩ := (H.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨s,Corner.regular_model hn hK hs.1 (fun i l h₁ h₂ =>
    lt_trans (add_lt_add_right hs.2 _) (hm i l h₁ h₂)),hb.le⟩

lemma ray_turn (θ : ℝ) : Bessel.ray (θ+π/2) = Side.turn (ray 1 θ) := by
  ext i
  fin_cases i <;> simp [Bessel.ray,Strict.axis,Side.turn,ray,cos_add_pi_div_two,sin_add_pi_div_two]

lemma turn_twice (v : Plane) : Side.turn (Side.turn v) = -v := by
  ext i
  fin_cases i <;> simp [Side.turn]

variable (M : RegularModel n K ρ)

lemma chart_direction (i : Fin n) :
    Bessel.ray (M.chart i).β = Side.turn (normal n i) := by
  change Bessel.ray (Corner.angle (normal n) (i-1) + Corner.gap (normal n) i + π/2) = _
  rw [ray_turn,Corner.forward M.three,← M.normal_eq]

lemma chart_inward (i : Fin n) :
    Bessel.tangent (M.chart i).β = -normal n i := by
  rw [← Bessel.ray_turn,chart_direction,turn_twice]

lemma chart_edge (i : Fin n) :
    Bessel.ray (M.chart i).β = vertex n (i+1) - vertex n i := by
  rw [chart_direction]
  have ha := Side.left_vertex M.three i
  rw [Contact.midpoint M.three] at ha
  unfold Side.edge at ha
  linear_combination (norm := module) (-2 : ℝ) • ha

lemma chart_order (i : Fin n) : (M.chart i).ν = (n:ℝ)/(n-2:ℝ) :=
  Corner.base_exponent M.three i

def inward (i : Fin n) (f : Plane → ℝ) (s : ℝ) : ℝ :=
  fderiv ℝ f (vertex n i + s • (vertex n (i+1)-vertex n i)) (-normal n i)

lemma chart_derivative (i : Fin n) (f : Plane → ℝ) :
    (M.chart i).sideDerivative f = inward i f := by
  funext s
  rw [Bessel.Chart.sideDerivative,chart_edge,chart_inward]
  rfl

lemma chart_chord (s y : ℝ) :
    Chord.point n s y = (M.chart 0).vertex + s • Bessel.ray (M.chart 0).β +
      y • Bessel.tangent (M.chart 0).β := by
  rw [chart_edge,chart_inward,Chord.point,Chord.forward_eq M.three,zero_add,smul_neg,sub_eq_add_neg]
  rfl

end SideKernel
end Polygon

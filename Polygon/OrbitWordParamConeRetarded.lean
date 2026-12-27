import Polygon.OrbitWordParamConeRays
import Polygon.OrbitHexWaveSommerfeldTime

/-! # The retarded wave profile of an arbitrary Dirichlet sector -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric Angle.Sommerfeld
variable {ω r s : ℝ}

def primary (ω ψ r s t : ℝ) :=
  imageSum ω ψ (fun θ => geometricWave (imageDistance r s θ) t)

def retarded (ω ψ r s t : ℝ) :=
  primary ω ψ r s t + diffractiveWave ω ψ r s t

lemma primary_heat (ha : 0 < a) (ω ψ r s : ℝ) :
    IntegrableOn (fun t => testing a t * primary ω ψ r s t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t * primary ω ψ r s t) =
      imageSum ω ψ (fun θ => exp (-(imageDistance r s θ ^ 2/(4*a)))/(4*π*a)) := by
  let S := sheets (π/ω) (π*ψ/ω)
  let f (j : ℤ) (t : ℝ) := if |imageAngle ω ψ j| < π then
    testing a t * geometricWave (imageDistance r s (imageAngle ω ψ j)) t else 0
  have hi (j : ℤ) (_ : j ∈ S) : IntegrableOn (f j) (Ioi (0:ℝ)) := by
    unfold f
    split_ifs
    · exact geometricWave_integrable ha (sqrt_nonneg _)
    · exact integrableOn_zero
  have he : (fun t => testing a t * primary ω ψ r s t) = fun t => ∑ j ∈ S, f j t := by
    funext t
    simp [primary,imageSum,S,f,Finset.mul_sum]
  rw [he,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun j _ => ?_⟩
  unfold f
  split_ifs
  · exact geometricWave_heat ha (sqrt_nonneg _)
  · exact integral_zero _ _

lemma retarded_heat (ha : 0 < a) (hω : 0 < ω) (hr : 0 < r) (hs : 0 < s) (ψ : ℝ) :
    IntegrableOn (fun t => testing a t * retarded ω ψ r s t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t * retarded ω ψ r s t) = rayResponse a ω r s ψ := by
  obtain ⟨hi,he⟩ := primary_heat ha ω ψ r s
  have hj := diffractiveWave_integrable ha hr hs hω ψ
  simp only [retarded,mul_add]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,he,diffractiveWave_heat ha hr hs hω,ray_response ha hω hr hs]

open scoped Classical in
def retardedPair (δ : ℝ) (x y : Plane) (t : ℝ) :=
  if x ∈ cone δ ∧ y ∈ cone δ then
    retarded (π-δ) (azimuth x - azimuth y) ‖x‖ ‖y‖ t -
    retarded (π-δ) (azimuth x + azimuth y) ‖x‖ ‖y‖ t
  else 0

theorem retarded_pair_heat (hd : δ ∈ Ioo 0 π) (x : Plane) :
    ∀ᵐ y ∂(volume : Measure Plane), ∀ a : ℝ, 0 < a →
      IntegrableOn (fun t => testing a t * retardedPair δ x y t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), testing a t * retardedPair δ x y t) = kernel δ a x y := by
  have hω := sub_pos.mpr hd.2
  filter_upwards [avoid_shift hd hω (azimuth x)] with y hy a ha
  by_cases h : x ∈ cone δ ∧ y ∈ cone δ
  · have hr := (azimuth_data hd h.1).1
    have hs := (azimuth_data hd h.2).1
    obtain ⟨h₁,h₂⟩ := hy h.2
    obtain ⟨hi,hi'⟩ := retarded_heat ha hω hr hs (azimuth x - azimuth y)
    obtain ⟨hj,hj'⟩ := retarded_heat ha hω hr hs (azimuth x + azimuth y)
    simp only [retardedPair,if_pos h,mul_sub]
    refine ⟨hi.sub hj,?_⟩
    rw [integral_sub hi hj,hi',hj',ray_kernel hd ha h.1 h.2 h₁ h₂]
  · have he : kernel δ a x y = 0 := by
      by_cases hy : y ∈ cone δ
      · rw [symm hd,off _ _ _ _ (fun hx => h ⟨hx,hy⟩)]
      exact off _ _ _ _ hy
    simp only [retardedPair,if_neg h,mul_zero,he]
    exact ⟨integrableOn_zero,integral_zero _ _⟩

end Polygon.CornerRate.Sector

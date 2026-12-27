import Polygon.OrbitWordParamConeAbsolute
import Polygon.OrbitWordParamConeRetarded

/-! # A uniform bound for test integrals of the retarded kernel -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric Angle.Sommerfeld
variable {ω r s ψ : ℝ}

def maxImages (ω : ℝ) :=
  (labels (π/ω*(-π)-2*π) (π/ω*π+2*π)).card

lemma sheets_bound (hω : 0 < ω) (hψ : |ψ| ≤ 2*ω) :
    (sheets (π/ω) (π*ψ/ω)).card ≤ maxImages ω := by
  have h : |π*ψ/ω| ≤ 2*π := by
    rw [abs_div,abs_of_pos hω,abs_mul,abs_of_pos pi_pos,div_le_iff₀ hω]
    nlinarith [pi_pos]
  refine Finset.card_le_card (fun j hj => ?_)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  obtain ⟨h₃,h₄⟩ := abs_le.mp h
  exact Finset.mem_Icc.mpr ⟨le_trans (monotone_index (by linarith)) h₁,
    h₂.trans (monotone_index (by linarith))⟩

lemma primary_bound (ha : 0 < a) (hω : 0 < ω) (hψ : |ψ| ≤ 2*ω) (r s : ℝ) :
    (∫ t in Ioi (0:ℝ), |testing a t * primary ω ψ r s t|) ≤ (maxImages ω:ℝ) * (1/(4*π*a)) := by
  have hp (t : ℝ) : 0 ≤ primary ω ψ r s t := by
    unfold primary imageSum
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · unfold geometricWave launch
      simp only [indicator_apply]
      split_ifs
      · unfold direct; positivity
      · exact le_rfl
    · exact le_rfl
  have he : (∫ t in Ioi (0:ℝ), |testing a t * primary ω ψ r s t|) =
      ∫ t in Ioi (0:ℝ), testing a t * primary ω ψ r s t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    exact abs_of_nonneg (mul_nonneg (by unfold testing;positivity) (hp _))
  rw [he,(primary_heat ha _ _ _ _).2,imageSum]
  refine (Finset.sum_le_card_nsmul _ _ (1/(4*π*a)) ?_).trans ?_
  · intro j _
    split_ifs
    · exact div_le_div_of_nonneg_right
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity)
    · positivity
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sheets_bound hω hψ) (by positivity)

def cost (a ω : ℝ) := (maxImages ω:ℝ) * (1/(4*π*a)) + 2/(a*ω)

lemma response_bound (ha : 0 < a) (hω : 0 < ω) (hk : 1 ≤ π/ω)
    (hψ : |ψ| ≤ 2*ω) (hr : 0 < r) (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), |testing a t * retarded ω ψ r s t|) ≤ cost a ω := by
  have hi := (primary_heat ha ω ψ r s).1
  have hj := diffractiveWave_integrable ha hr hs hω ψ
  refine le_trans ?_ (add_le_add (primary_bound ha hω hψ r s) (diffractive_bound ha hr hs hω hk ψ))
  rw [← integral_add hi.abs hj.abs]
  refine integral_mono ((retarded_heat ha hω hr hs ψ).1.abs) (hi.abs.add hj.abs) ?_
  intro t
  dsimp only [retarded,Pi.add_apply]
  rw [mul_add]
  exact abs_add_le _ _

theorem retarded_bound (hd : δ ∈ Ioo 0 π) (ha : 0 < a) (x y : Plane) :
    (∫ t in Ioi (0:ℝ), |testing a t * retardedPair δ x y t|) ≤ 2 * cost a (π-δ) := by
  have hω := sub_pos.mpr hd.2
  have hk : 1 ≤ π/(π-δ) := (one_le_div hω).mpr (sub_le_self _ hd.1.le)
  by_cases h : x ∈ cone δ ∧ y ∈ cone δ
  · obtain ⟨hr,⟨hx,hx'⟩,_⟩ := azimuth_data hd h.1
    obtain ⟨hs,⟨hy,hy'⟩,_⟩ := azimuth_data hd h.2
    have h₁ : |azimuth x - azimuth y| ≤ 2*(π-δ) := abs_le.mpr (by constructor <;> linarith)
    have h₂ : |azimuth x + azimuth y| ≤ 2*(π-δ) := abs_le.mpr (by constructor <;> linarith)
    have hi := (retarded_heat ha hω hr hs (azimuth x - azimuth y)).1
    have hj := (retarded_heat ha hω hr hs (azimuth x + azimuth y)).1
    rw [two_mul]
    refine le_trans ?_ (add_le_add (response_bound ha hω hk h₁ hr hs)
      (response_bound ha hω hk h₂ hr hs))
    rw [← integral_add hi.abs hj.abs]
    simp only [retardedPair,if_pos h,mul_sub]
    refine integral_mono ((hi.sub hj).abs) (hi.abs.add hj.abs) ?_
    intro t
    exact abs_sub _ _
  · simp only [retardedPair,if_neg h,mul_zero,abs_zero,integral_zero]
    unfold cost
    positivity

end Polygon.CornerRate.Sector

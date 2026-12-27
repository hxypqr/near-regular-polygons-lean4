import Polygon.OrbitHexWaveSommerfeldMovingDrift

/-! Truncate the physical momentum to a ball around the carrier.
This ball is contained in a fixed enlargement of the positive annulus. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def cap (hr : 0 < r) : ContDiffBump (0 : Plane) :=
  ⟨r/8,r/4,by positivity,by linarith⟩

def mask (hr : 0 < r) (s : ℝ) (η : Plane) : ℂ := cap hr (s • η)

def symbol (hr : 0 < r) (ξ : Plane) (s t : ℝ) (η : Plane) :=
  mask hr s η * drift ξ s t η

lemma mask_smooth (hr : 0 < r) (s : ℝ) : ContDiff ℝ ∞ (mask hr s) :=
  Complex.ofRealCLM.contDiff.comp ((cap hr).contDiff.comp (show ContDiff ℝ ∞ (fun x : Plane => s • x) by fun_prop))

lemma mask_norm (hr : 0 < r) (s : ℝ) (η : Plane) : ‖mask hr s η‖ ≤ 1 := by
  rw [mask,Complex.norm_real,Real.norm_of_nonneg (cap hr).nonneg]
  exact (cap hr).le_one

lemma mask_one (hr : 0 < r) (hs : 0 < s) (he : s * ‖η‖ ≤ r/8) :
    mask hr s η = 1 := by
  have hh : cap hr (s • η) = 1 := by
    apply (cap hr).one_of_mem_closedBall
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
  rw [mask,hh,Complex.ofReal_one]

lemma mask_zero (hr : 0 < r) (hs : 0 < s) (he : r/4 ≤ s * ‖η‖) :
    mask hr s η = 0 := by
  have hh : cap hr (s • η) = 0 := by
    apply (cap hr).zero_of_le_dist
    rwa [dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
  rw [mask,hh,Complex.ofReal_zero]

lemma symbol_far (hr : 0 < r) (hs : 0 < s) (he : r/4 < s * ‖η‖) (ξ : Plane) (t : ℝ) :
    symbol hr ξ s t =ᶠ[𝓝 η] 0 := by
  have hc : Continuous (fun y : Plane => s * ‖y‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with y hy
  rw [symbol,mask_zero hr hs (le_of_lt hy),zero_mul]
  rfl

lemma symbol_smooth (hr : 0 < r) (hs : 0 < s) (hξ : r ≤ ‖ξ‖) (t : ℝ) :
    ContDiff ℝ ∞ (symbol hr ξ s t) := by
  refine contDiff_iff_contDiffAt.mpr fun η => ?_
  rcases le_or_gt (s * ‖η‖) (r/4) with he|he
  · exact (mask_smooth hr s).contDiffAt.mul (drift_smooth (ξ:=ξ) (s:=s) (η:=η)
      (by rw [abs_of_pos hs]; linarith) t)
  exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq (symbol_far hr hs he ξ t)

lemma mask_jets (hr : 0 < r) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo (0:ℝ) (r/4), ∀ η : Plane,
      ‖iteratedFDeriv ℝ k (mask hr s) η‖ ≤ M := by
  let g := Complex.ofRealCLM ∘ ⇑(cap hr)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (cap hr).contDiff
  have hu : HasCompactSupport g :=
    (cap hr).hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  obtain ⟨M,hM⟩ := (hu.iteratedFDeriv k).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (m:=k) (WithTop.coe_le_coe.mpr le_top))
  refine ⟨(r/4)^k * |M|,by positivity,fun s hs η => ?_⟩
  have he := Annulus.norm_rescale hs.1 g 0 η k
  simp only [zero_add] at he
  change ‖iteratedFDeriv ℝ k (fun p => g (s • p)) η‖ ≤ _
  rw [he]
  exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2.le k)
    ((hM _).trans (le_abs_self M)) (norm_nonneg _) (by positivity)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving


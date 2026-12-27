import Polygon.OrbitWordParamConeOffProduct
import Polygon.OrbitHexWaveLocal

/-! # Noncritical contributions remain negligible after spatial and frequency integration -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable {U : Bool → Set Rays} {A : ι → Slab} {i : ι} {ε : ℝ}

structure Configuration (ι Ω : Type) where
  δ : ι → ℝ
  T : ι → ℝ
  f : Ω → ι → ℝ
  x : Ω → ι → Plane
  y : Ω → ι → Plane
  amplitude : Ω → ℂ

variable (A) in
def Configuration.density (G : Configuration ι Ω) (h : ℝ) (z : Ω) :=
  G.amplitude z * ∏ k, (A k).normalized (G.δ k) (G.x z k) (G.y z k) h (G.f z k) (G.T k)

structure Configuration.Off (G : Configuration ι Ω) (μ : Measure Ω)
    (i : ι) (U : Bool → Set Rays) (a b ε : ℝ) : Prop where
  angle : ∀ k, G.δ k ∈ Ioo (0:ℝ) π ∧ a ≤ π-G.δ k
  freq : ∀ k, Measurable (fun z => G.f z k)
  entry : ∀ k, Measurable (fun z => G.x z k)
  exit : ∀ k, Measurable (fun z => G.y z k)
  integrable : Integrable G.amplitude μ
  support : ∀ᵐ z ∂μ, G.amplitude z ≠ 0 →
    (∀ k, |G.f z k| ≤ b) ∧ ε ≤ |G.f z i| ∧
    ∀ e, physicalRays (G.δ i) (G.x z i) (G.y z i) e ∈ U e

theorem Rapid.integrated (H : (A i).Rapid U)
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Configuration ι Ω, G.Off μ i U a b ε →
      ∀ h : ℝ, 0 < h → h ≤ 1 → Integrable (G.density A h) μ ∧
      ‖∫ z, G.density A h z ∂μ‖ ≤ (∫ z, ‖G.amplitude z‖ ∂μ) * (C*h^j) := by
  obtain ⟨C,hC,hc⟩ := H.product A i hε ha hb j
  refine ⟨C,hC,fun G hG h hh hu => ?_⟩
  have hm (k) : Measurable (fun z =>
      (A k).normalized (G.δ k) (G.x z k) (G.y z k) h (G.f z k) (G.T k)) :=
    measurable_const.mul ((A k).physical_meas (hG.angle k).1 (hG.entry k) (hG.exit k)
      (hG.freq k) h (G.T k))
  have hd : AEStronglyMeasurable (G.density A h) μ :=
    hG.integrable.aestronglyMeasurable.mul
      (Finset.measurable_prod _ (fun k _ => hm k)).aestronglyMeasurable
  have he : ∀ᵐ z ∂μ, ‖G.density A h z‖ ≤ ‖G.amplitude z‖ * (C*h^j) := by
    filter_upwards [hG.support] with z hz
    by_cases ho : G.amplitude z = 0
    · simp [Configuration.density,ho]
    obtain ⟨hf,hi,hU⟩ := hz ho
    rw [Configuration.density,norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ (G.f z) (G.T) (G.x z) (G.y z)
      (fun k => ⟨(hG.angle k).1,(hG.angle k).2,hf k⟩) hi hU h hh hu) (norm_nonneg _)
  have hi := hG.integrable.norm.mul_const (C*h^j)
  rw [←integral_mul_const]
  exact ⟨hi.mono' hd he,norm_integral_le_of_norm_le hi he⟩

theorem Rapid.rate (H : (A i).Rapid U) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b)
    (G : ℝ → ℝ → Configuration ι Ω) (N : ℕ) (B : ℝ)
    (hG : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, (G h t).Off μ i U a b ε ∧
      (∫ z, ‖(G h t).amplitude z‖ ∂μ) ≤ B / h^N) (q : ℝ) :
    Rate q (fun h t => ∫ z, (G h t).density A h z ∂μ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨C,hC,hc⟩ := H.integrated (μ:=μ) hε ha hb (j+N)
  refine ⟨max 0 B*C,?_⟩
  filter_upwards [hG,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hg hh hu t ht
  change 0 < h at hh
  obtain ⟨he,hb⟩ := hg t ht
  refine (hc _ he h hh hu.le).2.trans ?_
  have h₀ := hb.trans (div_le_div_of_nonneg_right (le_max_right 0 B) (by positivity))
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ C*h^(j+N))).trans ?_
  rw [pow_add,show max 0 B / h^N * (C * (h^j*h^N)) = max 0 B*C*h^j by field_simp,
    ←Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu.le hj.le) (by positivity)

end Slab


end Polygon.Transfer.NormalForm.Cone

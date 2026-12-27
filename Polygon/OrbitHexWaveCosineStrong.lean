import Polygon.OrbitHexWaveCosine

/-! Strong continuity of the true Dirichlet wave group and the strong
cosine superposition as a bounded operator on the mass space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Transfer Tail
open scoped FourierTransform SchwartzMap

variable (K : Body) {C : Cutoff}

theorem strong (v : Mass K) : Continuous (fun t => U K t v) := by
  let P (n : ℕ) := ∑ i ∈ Finset.range n, (basis K).repr v i • basis K i
  have hP : Tendsto P atTop (𝓝 v) := ((basis K).hasSum_repr v).tendsto_sum_nat
  have hu : TendstoUniformly (fun n t => U K t (P n)) (fun t => U K t v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hP.eventually (Metric.ball_mem_nhds v hε)] with n hn t
    rw [dist_eq_norm,← map_sub,preserves,← dist_eq_norm,dist_comm]
    exact hn
  apply hu.continuous
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  simp only [P,map_sum,map_smul,U_basis]
  apply continuous_finsetSum
  intro i _
  unfold frequency phase
  fun_prop

def doubleCos (t : ℝ) := U K t + U K (-t)

lemma doubleCos_continuous (v : Mass K) : Continuous (fun t => doubleCos K t v) :=
  (strong K v).add ((strong K v).comp continuous_neg)

lemma doubleCos_norm (v : Mass K) (t : ℝ) : ‖doubleCos K t v‖ ≤ 2 * ‖v‖ := by
  rw [doubleCos,_root_.add_apply,two_mul]
  exact (norm_add_le _ _).trans (by rw [preserves,preserves])

def density (hc : Away C) (s h : ℝ) (v : Mass K) (τ : ℝ) :=
  signal hc τ • doubleCos K (s + 2*π*h*τ) v

lemma density_norm (hc : Away C) (s h : ℝ) (v : Mass K) (τ : ℝ) :
    ‖density K hc s h v τ‖ ≤ ‖signal hc τ‖ * (2 * ‖v‖) := by
  rw [density,norm_smul]
  exact mul_le_mul_of_nonneg_left (doubleCos_norm K v _) (norm_nonneg _)

lemma density_integrable (hc : Away C) (s h : ℝ) (v : Mass K) :
    Integrable (density K hc s h v) := by
  apply ((signal hc).integrable.norm.mul_const (2 * ‖v‖)).mono'
  · exact ((signal hc).continuous.smul ((doubleCos_continuous K v).comp
      (show Continuous (fun τ => s + 2*π*h*τ) by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall (density_norm K hc s h v)

def superposition (hc : Away C) (s h : ℝ) (W : Set ℝ) : Operators (Mass K) := by
  let L : Mass K →ₗ[ℂ] Mass K := {
    toFun := fun v => ∫ τ in W, density K hc s h v τ
    map_add' := by
      intro v w
      have he (τ : ℝ) : density K hc s h (v+w) τ =
          density K hc s h v τ + density K hc s h w τ := by
        simp only [density,map_add,smul_add]
      simp_rw [he]
      exact integral_add (density_integrable K hc s h v).integrableOn
        (density_integrable K hc s h w).integrableOn
    map_smul' := by
      intro r v
      have he (τ : ℝ) : density K hc s h (r • v) τ = r • density K hc s h v τ := by
        simp only [density,map_smul,smul_comm r]
      simp_rw [he]
      exact integral_smul _ _ }
  refine L.mkContinuous ((∫ τ in W, ‖signal hc τ‖) * 2) ?_
  intro v
  rw [mul_assoc,← integral_mul_const]
  exact norm_integral_le_of_norm_le
    ((signal hc).integrable.norm.integrableOn.mul_const _) (Eventually.of_forall
      (density_norm K hc s h v))

lemma superposition_apply (hc : Away C) (s h : ℝ) (W : Set ℝ) (v : Mass K) :
    superposition K hc s h W v = ∫ τ in W, density K hc s h v τ := rfl

end Polygon.Hexagon.Packet.Spectral

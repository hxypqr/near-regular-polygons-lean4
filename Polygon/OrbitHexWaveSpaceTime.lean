import Polygon.OrbitHexWaveSpeed
import Polygon.OrbitHexWaveDensity
import Polygon.OrbitHexWaveCosineTail

/-! Spatially separated factors vanish for the true time-localized
operator. The test uses support values of each mask with no regularity
assumption at the edge of its support. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Tail Transfer

variable {K : Body} {v : Mass K} {R t : ℝ} {m n : FilterMask}

theorem finite_speed (ht : |t| < R) (v : Mass K) :
    ∀ᵐ x ∂volume, (∀ᵐ y ∂volume, dist y x < R → v.val y = 0) →
      (doubleCos K t v).val x = 0 := by
  let r := (R-|t|)/2
  have hr : 0 < r := by unfold r; linarith
  let c := TopologicalSpace.denseSeq Plane
  have he : ∀ᵐ x ∂volume, ∀ i : ℕ,
      (∀ᵐ y ∂volume, dist y (c i) < R-r → v.val y = 0) →
      dist x (c i) + |t| < R-r → (Energy.propagate K t v).val x = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : ∀ᵐ y ∂volume, dist y (c i) < R-r → v.val y = 0
    · filter_upwards [Energy.finite_speed t hi] with x hx _ using hx
    · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [he,Lp.coeFn_smul (1/2:ℂ) (doubleCos K t v).val] with x hx hu hv
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane) x r hr
  change dist x (c i) < r at hi
  have h₀ : ∀ᵐ y ∂volume, dist y (c i) < R-r → v.val y = 0 := by
    filter_upwards [hv] with y hy hd
    apply hy
    linarith [dist_triangle y (c i) x,dist_comm x (c i)]
  have hz := hx i h₀ (by unfold r at *;linarith)
  change ((1/2:ℂ) • (doubleCos K t v).val) x = 0 at hz
  rw [hu,Pi.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

def Gap (m n : FilterMask) (R : ℝ) : Prop :=
  ∀ x y, m.f x ≠ 0 → n.f y ≠ 0 → R ≤ dist y x

theorem Gap.cosine (g : Gap m n R) (K : Body) (ht : |t| < R) (v : Mass K) :
    m.op K (doubleCos K t (n.op K v)) = 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [m.op_ae (doubleCos K t (n.op K v)),
    finite_speed ht (n.op K v),Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hm hx hz
  change includeMass K (m.op K (doubleCos K t (n.op K v))) x = (0:Ambient) x
  rw [hm,hz]
  by_cases h : m.f x = 0
  · simp [h]
  have hv : ∀ᵐ y ∂volume, dist y x < R → (n.op K v).val y = 0 := by
    filter_upwards [n.op_ae v] with y hy hd
    have he : n.f y = 0 := by
      by_contra hh
      exact hd.not_ge (g x y h hh)
    exact hy.trans (by rw [he,zero_mul])
  change m.f x * (doubleCos K t (n.op K v)).val x = 0
  rw [hx hv,mul_zero]

theorem Gap.localCos_zero (g : Gap m n R) (K : Body) {C : Cutoff} (hc : Away C)
    {δ : ℝ} (h : ℝ) (ht : |t| + δ ≤ R) :
    m.op K * localCos K hc t h δ * n.op K = 0 := by
  ext1 v
  change m.op K (localCos K hc t h δ (n.op K v)) = 0
  rw [localCos,superposition_apply,
    ← (m.op K).integral_comp_comm (density_integrable K hc t h (n.op K v)).integrableOn]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (near_measurable h δ)] with τ hτ
  have hu : |t + 2*π*h*τ| < R := (abs_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt le_rfl (show |2*π*h*τ| < δ from hτ)).trans_le ht)
  rw [density,map_smul,g.cosine K hu,smul_zero]
  rfl


theorem off_band {C : Cutoff} (hc : Away C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (m n : FilterMask) (s h : ℝ),
      Gap m n (|s|+δ) → 0 < h →
        ‖m.op K * (U K s * band K C h) * n.op K‖ ≤ M * h^k := by
  obtain ⟨M,hM,h⟩ := rapid_local hc hd k
  refine ⟨M,hM,fun K m n s u g hu => ?_⟩
  let A := U K s * band K C u - localCos K hc s u δ
  have he : m.op K * (U K s * band K C u) * n.op K = m.op K * A * n.op K := by
    unfold A
    rw [mul_sub,sub_mul,g.localCos_zero K hc u le_rfl,sub_zero]
  rw [he]
  refine (norm_mul_le (m.op K * A) (n.op K)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg (m.op K * A)) (n.op_bound K)).trans ?_
  exact (norm_mul_le (m.op K) A).trans
    ((mul_le_of_le_one_left (norm_nonneg A) (m.op_bound K)).trans (h K s u hu))

end Polygon.Hexagon.Packet.Spectral

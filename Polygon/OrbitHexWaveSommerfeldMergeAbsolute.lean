import Polygon.OrbitHexWaveSommerfeldMergeSum
import Polygon.OrbitHexWaveSommerfeldTraceAction

/-! Rapid fusion inside an arbitrary bounded product, including a
product consisting of the two adjacent slabs alone. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Tail Transfer NormalForm.Cone ContinuousLinearMap
open scoped InnerProductSpace

variable {K : Body} {T U : Operators (Mass K)} {d e : ℕ → ℂ} {ι : Type} {M : ℝ}

theorem action_norm (b : HilbertBasis ι ℂ Ambient) (A B : Operators Ambient)
    (ha : ∀ i, T (basis K i) = d i • basis K i)
    (hd : Budget M (fun i => ‖d i‖)) :
    ‖spatialTrace b (A * padded K T * B)‖ ≤ ‖A‖ * ‖B‖ * M := by
  have hn (X : Operators Ambient) (j) : ‖X (mode K j)‖ ≤ ‖X‖ :=
    (X.le_opNorm _).trans (by rw [(ortho K).norm_eq_one,mul_one])
  have he (j) : ‖⟪adjoint B (mode K j),A (mode K j)⟫_ℂ‖ ≤ ‖A‖ * ‖B‖ := by
    have hB := hn (adjoint B) j
    rw [adjoint.norm_map] at hB
    rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hB (hn A j) (norm_nonneg (A (mode K j))) (norm_nonneg B))
  have hb : Budget (‖A‖ * ‖B‖ * M)
      (fun j => ‖d j * ⟪adjoint B (mode K j),A (mode K j)⟫_ℂ‖) := by
    refine (hd.mul (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mono
      (fun _ => norm_nonneg _) (fun j => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (he j) (norm_nonneg _)
  rw [spatialTrace,(action_sum b A B ha hd.1).tsum_eq]
  exact (norm_tsum_le_tsum_norm hb.1).trans hb.2

theorem action_gap (b : HilbertBasis ι ℂ Ambient) (A B : Operators Ambient)
    (ha : ∀ i, T (basis K i) = d i • basis K i)
    (hb : ∀ i, U (basis K i) = e i • basis K i)
    (hd : Summable (fun i => ‖d i‖)) (he : Summable (fun i => ‖e i‖))
    (hgap : Budget M (fun i => ‖d i - e i‖)) :
    ‖spatialTrace b (A * padded K T * B) - spatialTrace b (A * padded K U * B)‖ ≤
      ‖A‖ * ‖B‖ * M := by
  have h₀ : ∀ i, (T-U) (basis K i) = (d i-e i) • basis K i := by
    intro i
    rw [_root_.sub_apply,ha,hb,sub_smul]
  have h := action_norm b A B h₀ hgap
  rw [padded_sub,mul_sub,sub_mul] at h
  unfold spatialTrace at *
  rw [← (action_sum b A B ha hd).summable.tsum_sub (action_sum b A B hb he).summable]
  simpa only [_root_.sub_apply,inner_sub_right] using h

variable {C D E : Cutoff} {W V Z : Slab} {t s : ℝ}

theorem Merge.trace_absolute (H : Merge D C E) (hd : Away D) (hc : Away C) (he : Away E)
    (hw : W.Captures t) (hv : V.Captures s) (hz : Z.Captures (t+s)) {σ : ℝ}
    (hσ : 0 < σ) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (A B : Operators Ambient),
      ‖spatialTrace b (A * (padded K (smooth K W hd h t) * padded K (smooth K V hc h s)) * B) -
       spatialTrace b (A * padded K (smooth K Z he h (t+s)) * B)‖ ≤
         M * ‖A‖ * ‖B‖ * h^q := by
  obtain ⟨M,hM,hm⟩ := H.absolute hd hc he hw hv hz hσ q
  obtain ⟨_,_,ha⟩ := double_absolute W V hd hc hσ
  obtain ⟨_,_,hb⟩ := smooth_absolute Z he hσ
  refine ⟨M,hM,fun K hK h hh hu ι b A B => ?_⟩
  rw [padded_product,show M * ‖A‖ * ‖B‖ * h^q = ‖A‖ * ‖B‖ * (M*h^q) by ring]
  exact action_gap b A B (double_diagonal K W V hd hc h t s)
    (smooth_diagonal K Z he h (t+s)) (ha K hK h t s hh hu).1 (hb K hK h (t+s) hh hu).1
    (hm K hK h hh hu)

end Polygon.Hexagon.Packet.Spectral.Window


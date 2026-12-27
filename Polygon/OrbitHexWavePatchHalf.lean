import Polygon.OrbitHexWavePatchUniform

/-! Local comparison directly for the full band-limited half-waves.
The number of chart errors is fixed before h and the deformation are
chosen, so all positive powers of h remain available. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

def Layout.half (A : Layout) (Q : Fin A.count → Body) (C : Cutoff)
    (h t : ℝ) : Operators Ambient :=
  ∑ i, padded (Q i) (nested (Q i) C h t) * (A.m i).multiplier

theorem Layout.rapid (A : Layout) {C : Cutoff} (hc : Away C) {ρ : ℝ} (hρ : 0 < ρ)
    (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (v : Fin 6 → Plane), A.Valid K v ρ →
      ∃ Q : Fin A.count → Body, (∀ i, (Q i).pts = corner v (A.edge i) (A.c i) (3*ρ)) ∧
        ∀ h t : ℝ, 0 < h → |t| < ρ →
        ‖padded K (nested K C h t) - A.half Q C h t‖ ≤ M * h^k := by
  obtain ⟨M,hM,he⟩ := rapid_agreement hc hρ k
  refine ⟨(A.count:ℝ)*M,by positivity,?_⟩
  rintro K v ⟨hm,ht,hh⟩
  choose Q hs hg using hh
  refine ⟨Q,hs,fun h t h₀ h₁ => ?_⟩
  rw [padded_resolve A.m ht,Layout.half,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin A.count, M*h^k := Finset.sum_le_sum fun i _ =>
      he K (Q i) (A.m i) (A.c i) (3*ρ) ρ t h (hg i) (hm i) hρ (by linarith) h₀
    _ = _ := by simp [mul_assoc]

lemma restrictTo_bound (K : Body) (T : Operators Ambient) :
    ‖restrictTo K T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (restrictTo K T) (norm_nonneg T)
  intro x
  exact ((closed K).norm_orthogonalProjectionOnto_apply_le (T x.val)).trans (T.le_opNorm x.val)

lemma restrictTo_difference (K : Body) (F : Operators (Mass K)) (T : Operators Ambient) :
    ‖F - restrictTo K T‖ ≤ ‖padded K F - T‖ := by
  have hp : restrictTo K (padded K F) = F := by
    simpa only [pow_one] using restrict_power K F 1
  have he : restrictTo K (padded K F - T) = F - restrictTo K T := by
    refine Eq.trans (b:=restrictTo K (padded K F) - restrictTo K T) ?_ (by rw [hp])
    ext1 x
    exact map_sub (closed K).orthogonalProjectionOnto (padded K F x.val) (T x.val)
  rw [← he]
  exact restrictTo_bound K (padded K F - T)

lemma power_estimate {K : Body} {F G : Operators (Mass K)} {ε : ℝ}
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hf : ‖F‖ ≤ 1) (h : ‖F-G‖ ≤ ε) (n : ℕ) :
    ‖F^n-G^n‖ ≤ ε * 3^n := by
  have hb := roll_error (K:=K) (F:=fun _ => F) (G:=fun _ => G)
    he hu (fun _ => hf) (fun _ => h) (List.replicate n (singleStep 0))
  rw [repeat_roll,repeat_roll,List.length_replicate] at hb
  exact hb

end Polygon.Hexagon.Packet.Spectral.Charts

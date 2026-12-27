import Polygon.OrbitHexWaveInverseJet

/-! A smooth global extension of the reciprocal in one chart,
without requiring a phase derivative bound outside the chart. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory Metric
open scoped ContDiff

variable {p : ℝ → ℝ} {g : ℝ → ℂ} {n : ℕ} {D R C : ℝ}

lemma reciprocal (hg : ContDiff ℝ ∞ g) (hD : 0 < D) (hR : 0 < R)
    (hgap : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ ‖g x‖ * (D*R)) :
    ∃ r : ℝ → ℂ, ContDiff ℝ ∞ r ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, r * g =ᶠ[𝓝 x] fun _ => 1 := by
  let δ := 1 / (D*R)
  have hδ : 0 < δ := by unfold δ; positivity
  let b : ContDiffBump (0:ℂ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let u : ℝ → ℂ := fun t => 1 - ↑(b (g t))
  have hu : ContDiff ℝ ∞ u :=
    contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp hg))
  refine ⟨u * g⁻¹,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : g x = 0
    · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
      have hv : ∀ᶠ y in 𝓝 x, ‖g y‖ < δ/4 :=
        hg.continuous.norm.continuousAt.eventually (eventually_lt_nhds (by
          simp only [hx,norm_zero]; positivity))
      filter_upwards [hv] with y hy
      have hz : g y ∈ closedBall (0:ℂ) b.rIn := by
        rw [mem_closedBall,dist_zero_right]
        exact hy.le
      simp [u,b.one_of_mem_closedBall hz]
    · exact hu.contDiffAt.mul (hg.contDiffAt.inv hx)
  · intro x hx
    have hl : δ ≤ ‖g x‖ := (div_le_iff₀ (by positivity : 0 < D*R)).mpr (hgap x hx)
    have hv : ∀ᶠ y in 𝓝 x, δ/2 < ‖g y‖ :=
      hg.continuous.norm.continuousAt.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [hv] with y hy
    have hz : b.rOut ≤ dist (g y) 0 := by rw [dist_zero_right]; exact hy.le
    have hn : g y ≠ 0 := norm_pos_iff.mp (by linarith)
    simp [u,b.zero_of_le_dist hz,hn]

lemma cast_iterated (hp : ContDiff ℝ ∞ p) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => (p t:ℂ)) x = ↑(iteratedDeriv k p x) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun t => (p t:ℂ)) = fun t => ↑(deriv p t) := by
      funext t
      exact (hp.differentiable (by simp) t).hasDerivAt.ofReal_comp.deriv
    rw [iteratedDeriv_succ',hd,ih (smooth_deriv hp),iteratedDeriv_succ']

theorem smooth_inverse (hp : ContDiff ℝ ∞ p) (hD : 0 < D) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hgap : ∀ x ∈ Set.Icc (0:ℝ) 1, 1 ≤ |deriv p x| * (D*R))
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv (i+1) p x| ≤ C) :
    ∃ r : ℝ → ℂ, ContDiff ℝ ∞ r ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, r x * ↑(deriv p x) = 1) ∧
      Jets r n (D*growth n C D ^ n * R) R := by
  let g : ℝ → ℂ := fun t => ↑(deriv p t)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (smooth_deriv hp)
  have hn (x) (hx : x ∈ Set.Icc (0:ℝ) 1) : 1 ≤ ‖g x‖ * (D*R) := by
    simpa [g] using hgap x hx
  obtain ⟨r,hr,he⟩ := reciprocal hg hD (zero_lt_one.trans_le hR) hn
  refine ⟨r,hr,fun x hx => (he x hx).self_of_nhds,?_⟩
  intro k hk x hx
  have hh (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : ‖iteratedDeriv i g x‖ ≤ C := by
    unfold g
    rw [cast_iterated (smooth_deriv hp),Complex.norm_real,Real.norm_eq_abs,
      ← iteratedDeriv_succ']
    exact hc x hx i hi hi'
  refine (inverse_control hr hg (he x hx) hD hR hC (hn x hx) hh k hk).trans ?_
  rw [mul_pow]
  have hl := pow_le_pow_right₀ (growth_ge n hC hD.le) hk
  have hu : 0 < R := zero_lt_one.trans_le hR
  calc
    _ = D * (growth n C D)^k * R * R^k := by ring
    _ ≤ _ := by gcongr

end Polygon.Hexagon.Packet.Strict

import Polygon.AllOrderMomentBand

/-! # Mirror compression for arbitrary linear tests on polynomial functions

In fixed degree, a linear functional is determined by finitely many point
evaluations. This allows continuation and successive residue limits before
passing to any quotient of polynomial jets.
-/
noncomputable section
namespace Polygon.Transfer
open Real Filter Topology Module Tail OrbitMark OrbitMark.Closing OrbitFactor Wave

variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Dual ℝ (E → ℝ)}

theorem continue_zero {f : ℝ → E → ℝ} {I : Set ℝ} {z : ℝ}
    (hi : IsPreconnected I) (hz : z ∈ I)
    (hf : ∀ t ∈ I, Grid.Degree d (f t))
    (ha : ∀ x, AnalyticOnNhd ℝ (fun t => f t x) I)
    (hm : ∃ᶠ t in 𝓝[≠] z, t ∈ I ∧ Λ (f t) = 0) :
    ∀ t ∈ I, Λ (f t) = 0 := by
  intro t ht
  obtain ⟨μ,hμ⟩ := finite_samples Λ d
  let F (r : ℝ) (i : Index E d) := f r (Wave.point E i)
  have hF : AnalyticOnNhd ℝ F I := AnalyticOnNhd.pi
    (f := fun i : Index E d => fun r => f r (Wave.point E i)) (fun i => ha _)
  let T := LinearMap.toContinuousLinearMap μ
  have hT : AnalyticOnNhd ℝ (T ∘ F) I := fun r hr =>
    (T.analyticAt (F r)).comp (hF r hr)
  have he (r : ℝ) (hr : r ∈ I) : (T ∘ F) r = Λ (f r) := hμ _ (hf r hr)
  have ho : ∃ᶠ r in 𝓝[≠] z, (T ∘ F) r = 0 :=
    hm.mono fun r hr => (he r hr.1).trans hr.2
  rw [← he t ht]
  exact hT.eqOn_zero_of_preconnected_of_frequently_eq_zero hi hz ho ht

lemma residue_zero {Γ α : Type} [Fintype Γ] {l : Filter α} [NeBot l]
    {W : α → Γ → ℝ} {ξ : α → Γ → Dual ℝ E}
    {c : α → ℝ} {v : Γ → ℝ} {η : Γ → Dual ℝ E}
    (hm : ∀ᶠ t in l, Λ (moment (W t) (ξ t) d) = 0)
    (hw : ∀ γ, Tendsto (fun t => c t * W t γ) l (𝓝 (v γ)))
    (hx : ∀ γ x, Tendsto (fun t => ξ t γ x) l (𝓝 (η γ x))) :
    Λ (moment v η d) = 0 := by
  have hh := apply_limit Λ (f := fun t => c t • moment (W t) (ξ t) d)
    (fun t => Grid.Degree.scale _ (moment_degree _ _ _)) (moment_degree v η d)
    (l := l) (by
      intro x
      simp only [Pi.smul_apply, smul_eq_mul, Wave.moment, Finset.mul_sum]
      apply tendsto_finsetSum Finset.univ
      intro γ _
      simpa only [mul_assoc] using (hw γ).mul ((hx γ x).pow d))
  apply tendsto_nhds_unique hh
  apply tendsto_const_nhds.congr'
  filter_upwards [hm] with t ht
  simp [map_smul, ht]

end

variable {Λ : Dual ℝ (space n → ℝ)}

theorem Calculation.annihilate (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (hwave : KillsBands hn hR d Λ) {f : space n → ℝ} (h : Calculation hn hR d f) :
    Λ f = 0 := by
  induction h with
  | wave C r k L amp phase w ξ he => exact hwave C r k L amp phase w ξ he
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | scale c _ h => rw [map_smul, h, smul_zero]
  | extend hi hz ht hf ha hb _ ih =>
    exact continue_zero hi hz hf ha (hb.mono fun t ht => ⟨ht.2,ih t ht.1⟩) _ ht
  | @wrap m C u hu g ξ hg hg' hx hx' B hb _ ih =>
    have h : ∀ᶠ t in 𝓝[≠] (0:ℝ),
        Λ (moment (C.partialWeight n u t (g t 0)) (ξ t 0) d) = 0 := by
      filter_upwards [C.first h₅ h₆ hu hg,hx,hb] with t hw hξ hm
      exact residue_zero (c:=OrbitMark.Closing.Contact.normal n) (W:=fun s => C.initial n u t s (g t s))
        (ξ:=ξ t) (hm.mono fun s hs => ih t s hs) hw (fun i x => (hξ i x).tendsto.mono_left nhdsWithin_le_nhds)
    exact residue_zero (c:=fun t => OrbitMark.Closing.Contact.normal n (-t))
      (W:=fun t => C.partialWeight n u t (g t 0)) (ξ:=fun t => ξ t 0)
      h (C.second h₅ h₆ hu hg') (fun i x => (hx' i x).tendsto.mono_left nhdsWithin_le_nhds)

end Polygon.Transfer

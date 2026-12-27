import Polygon.WaveMirror

/-! Clearing poles and retaining the leading residue in the span of cycle moments.
Each variable can be continued separately after fixing the earlier variables.
The actual path enumeration, pole orders and the surviving orbit data remain inputs. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Finset
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] {k d : ℕ} {P : Presentation E U k} {a : ℝ → U}

private lemma test_membership {S : Submodule ℝ U} {y : U}
    (h : ∀ L : Dual ℝ U, L ∈ S.dualAnnihilator → L y = 0) : y ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S)]
  exact (Submodule.mem_dualCoannihilator _).mpr h

section Limits
variable [FiniteDimensional ℝ E]

/-- Pointwise limits suffice for residue extraction because the degree is fixed. -/
theorem limit_in_span {α : Type*} {l : Filter α} [NeBot l]
    {f : α → E → ℝ} {g : E → ℝ}
    (hf : ∀ t, Grid.Degree d (f t)) (hg : Grid.Degree d g)
    (hm : ∀ᶠ t in l, P.project (f t) ∈ cycleSpan P a d)
    (ht : ∀ x, Tendsto (fun t => f t x) l (𝓝 (g x))) :
    P.project g ∈ cycleSpan P a d := by
  apply test_membership
  intro L hL
  have hh := apply_limit (L.comp P.project) hf hg ht
  have hz : Tendsto (fun t => (L.comp P.project) (f t)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm] with t h
    exact ((Submodule.mem_dualAnnihilator _).mp hL _ h).symm
  exact tendsto_nhds_unique hh hz

/-- Continue a denominator-cleared family from any accumulating set of
admissible parameters. Its other parameters may already be specialized. -/
theorem continue_span {f : ℝ → E → ℝ} {I : Set ℝ} {z : ℝ}
    (hi : IsPreconnected I) (hz : z ∈ I)
    (hf : ∀ t ∈ I, Grid.Degree d (f t))
    (ha : ∀ x, AnalyticOnNhd ℝ (fun t => f t x) I)
    (hm : ∃ᶠ t in 𝓝[≠] z, t ∈ I ∧ P.project (f t) ∈ cycleSpan P a d) :
    ∀ t ∈ I, P.project (f t) ∈ cycleSpan P a d := by
  intro t ht
  apply test_membership
  intro L hL
  obtain ⟨μ,hμ⟩ := finite_samples (L.comp P.project) d
  let F (r : ℝ) (i : Index E d) := f r (point E i)
  have hF : AnalyticOnNhd ℝ F I := AnalyticOnNhd.pi
    (f := fun i : Index E d => fun r => f r (point E i)) (fun i => ha _)
  let T := LinearMap.toContinuousLinearMap μ
  have hT : AnalyticOnNhd ℝ (T ∘ F) I := fun r hr =>
    (T.analyticAt (F r)).comp (hF r hr)
  have he (r : ℝ) (hr : r ∈ I) : (T ∘ F) r = L (P.project (f r)) := hμ _ (hf r hr)
  have ho : ∃ᶠ r in 𝓝[≠] z, (T ∘ F) r = 0 :=
    hm.mono fun r hr => (he r hr.1).trans ((Submodule.mem_dualAnnihilator _).mp hL _ hr.2)
  rw [← he t ht]
  exact hT.eqOn_zero_of_preconnected_of_frequently_eq_zero hi hz ho ht

omit [FiniteDimensional ℝ E] in
/-- Divide out a common scalar at a regular parameter, then use the result
as input to another continuation or to a residue limit. -/
lemma cancel_factor {f : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : P.project (c • f) ∈ cycleSpan P a d) : P.project f ∈ cycleSpan P a d := by
  rw [map_smul] at h
  exact ((cycleSpan P a d).smul_mem_iff hc).mp h

variable {Γ : Type*} [Fintype Γ] {α : Type*} {l : Filter α} [NeBot l]

/-- Multiplying by a common factor (for example a product of pole equations)
and taking the limit preserves membership. Killed paths need only have zero
normalized contribution, even if their individual covectors diverge. -/
theorem residue {W : α → Γ → ℝ} {ξ : α → Γ → Dual ℝ E}
    {c : α → ℝ} {v : Γ → ℝ} {η : Γ → Dual ℝ E}
    (hm : ∀ᶠ t in l, P.project (moment (W t) (ξ t) d) ∈ cycleSpan P a d)
    (hr : ∀ γ x, Tendsto (fun t => c t * (W t γ * (ξ t γ x)^d)) l
      (𝓝 (v γ * (η γ x)^d))) :
    P.project (moment v η d) ∈ cycleSpan P a d := by
  apply limit_in_span (l := l) (f := fun t => c t • moment (W t) (ξ t) d)
    (fun t => .scale _ (moment_degree _ _ _)) (moment_degree _ _ _)
  · filter_upwards [hm] with t ht
    rw [map_smul]
    exact (cycleSpan P a d).smul_mem _ ht
  · intro x
    simp only [Pi.smul_apply, smul_eq_mul, moment, Finset.mul_sum]
    exact tendsto_finsetSum univ (fun γ _ => hr γ x)

theorem residue_regular {W : α → Γ → ℝ} {ξ : α → Γ → Dual ℝ E}
    {c : α → ℝ} {v : Γ → ℝ} {η : Γ → Dual ℝ E}
    (hm : ∀ᶠ t in l, P.project (moment (W t) (ξ t) d) ∈ cycleSpan P a d)
    (hw : ∀ γ, Tendsto (fun t => c t * W t γ) l (𝓝 (v γ)))
    (hx : ∀ γ x, Tendsto (fun t => ξ t γ x) l (𝓝 (η γ x))) :
    P.project (moment v η d) ∈ cycleSpan P a d := by
  apply residue (c := c) hm
  intro γ x
  simpa only [mul_assoc] using (hw γ).mul ((hx γ x).pow d)

end Limits

variable {Γ G : Type*} [Fintype Γ] [Group G] {v : Γ → ℝ} {η : Γ → Dual ℝ E}

/-- The surviving cycles may be different, provided all nonzero terms yield
the target power after projection. -/
theorem collapse {ζ : Dual ℝ E} (h : P.project (moment v η d) ∈ cycleSpan P a d)
    (ho : ∀ γ, v γ ≠ 0 → P.project (power d (η γ)) = P.project (power d ζ))
    (hw : ∑ γ, v γ ≠ 0) : P.project (power d ζ) ∈ cycleSpan P a d := by
  have he : moment v η d = ∑ γ, v γ • power d (η γ) := by
    funext x
    simp [moment, power, Finset.sum_apply]
  have hm : P.project (moment v η d) = (∑ γ, v γ) • P.project (power d ζ) := by
    rw [he,map_sum,Finset.sum_smul]
    apply sum_congr rfl
    intro γ _
    rw [map_smul]
    by_cases hv : v γ = 0
    · rw [hv,zero_smul,zero_smul]
    rw [ho γ hv]
  rw [hm] at h
  exact ((cycleSpan P a d).smul_mem_iff hw).mp h

theorem collapse_orbit (ρ : G →* (E ≃ₗ[ℝ] E))
    (hp : ∀ f : E → ℝ, ∀ s : G, P.project (f ∘ ρ s) = P.project f)
    {ζ : Dual ℝ E} (h : P.project (moment v η d) ∈ cycleSpan P a d)
    (ho : ∀ γ, v γ ≠ 0 → ∃ g, η γ = ζ.comp (ρ g).toLinearMap)
    (hw : ∑ γ, v γ ≠ 0) : P.project (power d ζ) ∈ cycleSpan P a d := by
  apply collapse h _ hw
  intro γ hv
  obtain ⟨g,hg⟩ := ho γ hv
  rw [hg]
  exact hp (power d ζ) g

/-- A common sign is enough. The factor may be negative. -/
lemma same_sign_sum {c : ℝ} (h : ∀ γ, 0 ≤ c*v γ) (h' : ∃ γ, 0 < c*v γ) :
    ∑ γ, v γ ≠ 0 := by
  obtain ⟨γ,hγ⟩ := h'
  have ht : 0 < ∑ i, c*v i := sum_pos' (fun i _ => h i) ⟨γ,mem_univ _,hγ⟩
  rw [← mul_sum] at ht
  exact right_ne_zero_of_mul ht.ne'

end Polygon.Wave


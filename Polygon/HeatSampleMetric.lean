import Polygon.HeatSampleFactor

/-! # Local stability at fixed heat times

Transfer from the invariant coordinates to the Hausdorff distance modulo
rigid motions. The statement uses the unnormalized Dirichlet heat trace. -/
noncomputable section
namespace Polygon
open OrbitMark OrbitFactor Filter Topology Metric
variable {n : ℕ} {R : Body} {ι κ : Type} [Fintype ι] [Fintype κ]

def LocalHeat (n : ℕ) (R : Body) (t : κ → ℝ) (α : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ P Q : Body, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
      gap P Q ≤ C * (heatError t P Q)^α

theorem LocalHeat.finite {t : κ → ℝ} {α : ℝ} (h : LocalHeat n R t α) (ha : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∀ P Q : Body, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
      (∀ i, heat P (t i) = heat Q (t i)) → Congruent P Q := by
  obtain ⟨r,C,hr,_,h⟩ := h
  refine ⟨r,hr,fun P Q hp hq hx hy he => ?_⟩
  have h₁ := h P Q hp hq hx hy
  have h₂ : heatError t P Q = 0 := norm_eq_zero.mpr (funext fun i => sub_eq_zero.mpr (he i))
  rw [h₂,Real.zero_rpow ha.ne',mul_zero] at h₁
  obtain ⟨e,he'⟩ := gap_attained P Q
  exact congruent_of_fit (he'.trans_le h₁)

theorem LocalHeat.exponent (hn : 3 ≤ n) (hR : Regular n R)
    {t : κ → ℝ} (ht : ∀ i, 0 < t i) {α : ℝ} (h : LocalHeat n R t α) :
    α ≤ 1/(n:ℝ) := by
  by_contra! hb
  obtain ⟨r,C,hr,hC,h⟩ := h
  obtain ⟨P,Q,hp,hq,hx,hy,_,he⟩ := heat_exponent_obstruction hn hR t ht hb hr zero_lt_one hC
  exact he.not_ge (h P Q hp hq hx hy)

namespace HeatSample
variable [NeZero n]

omit [NeZero n] in
theorem heat_congr (t : κ → ℝ) {P Q P' Q' : Body} (hp : Congruent P P') (hq : Congruent Q Q') :
    heatError t Q' P' = heatError t P Q := by
  have h (i : κ) : heat Q' (t i) - heat P' (t i) = -(heat P (t i) - heat Q (t i)) := by
    simp only [heat,eigen_congr hp,eigen_congr hq,neg_sub]
  exact (congrArg norm (show (fun i => heat Q' (t i) - heat P' (t i)) =
    -(fun i => heat P (t i) - heat Q (t i)) from funext h)).trans (norm_neg _)

private theorem pow_scale {a b C M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 < C) (hM : 0 < M) (h : a^n ≤ M * (C*b)) :
    a ≤ (M*C)^(1/(n:ℝ)) * b^(1/(n:ℝ)) := by
  rw [← mul_assoc] at h
  have he := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity : 0 ≤ 1/(n:ℝ))
  rw [Real.mul_rpow (mul_pos hM hC).le hb,one_div,
    Real.pow_rpow_inv_natCast ha (NeZero.ne n)] at he
  rw [one_div]
  exact he

omit [NeZero n] in
private theorem gap_mark {G V : Type} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V →ₗ[ℝ] V)}
    (D : Orbit.Marking n R ρ) (p : ι → V → ℝ) (hc : Fintype.card G = 2*n)
    (ho : OrbitMetric.Orthogonal ρ) (hp : OrbitMetric.Generates ρ p)
    (hi : ∀ i g x, p i (ρ g x) = p i x) (hd : OrbitMetric.Degrees p n) :
    ∃ M : ℝ, 0 < M ∧ ∀ P Q, NGon n P → NGon n Q → gap P R < D.r → gap Q R < D.r →
      ‖D.mark Q‖ ≤ 1/2 → ‖D.mark P‖ ≤ 1/2 →
      gap P Q ^ n ≤ M * ‖coords p (D.mark Q) - coords p (D.mark P)‖ := by
  obtain ⟨M,hM,hm⟩ := OrbitMetric.generator_stability ρ p hc ho hp hi hd
  refine ⟨D.bound ^ n * M, mul_pos (pow_pos D.bound_pos _) hM,?_⟩
  intro P Q hP hQ hx hy hq hp'
  obtain ⟨g,hg⟩ := hm _ _ hq hp'
  obtain ⟨e,he⟩ := D.fit hP hQ hx hy g
  refine (pow_le_pow_left₀ (gap_nonneg _ _) ((gap_le _ _ e).trans he) n).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg D.bound_pos.le n)
  have hu : coords p (D.mark Q) - coords p (D.mark P) =
      fun i => p i (D.mark Q) - p i (D.mark P) := by
    funext i
    simp only [Pi.sub_apply,coords,sub_sub_sub_cancel_right]
  rw [hu]
  exact hg

set_option maxHeartbeats 500000 in
theorem polygon_gap (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι) :
    ∃ M : ℝ, 0 < M ∧ ∀ P Q, NGon n P → NGon n Q →
      gap P R < (marking hn hR).r → gap Q R < (marking hn hR).r →
      ‖mark hn R Q‖ ≤ 1/2 → ‖mark hn R P‖ ≤ 1/2 →
      gap P Q ^ n ≤ M * ‖coord hn R A.p Q - coord hn R A.p P‖ :=
  gap_mark (V:=↥(space n)) (G:=DihedralGroup n) (marking hn hR) A.p
    (DihedralGroup.card (n:=n)) (orthogonal n) A.generates A.invariant A.degrees

set_option maxHeartbeats 1200000 in
theorem local_heat (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (t : κ → ℝ) (ht : ∀ i, 0 < t i)
    (hd : Detects A ((Tail.marked_estimates hn hR).marked.fullRow A ∘ t)) :
    LocalHeat n R t (1/(n:ℝ)) := by
  obtain ⟨C,hC,S,hS,h⟩ := on_image hn hR A t ht hd
  have hu : ∀ᶠ x in 𝓝 (0:space n), x ∈ S ∧ ‖x‖ ≤ 1/2 := by
    filter_upwards [hS,closedBall_mem_nhds (0:space n) (by norm_num : (0:ℝ) < 1/2)]
      with x hx hy
    exact ⟨hx,by simpa [mem_closedBall] using hy⟩
  obtain ⟨r,hr,hsmall⟩ := close_mark hn hR hu
  obtain ⟨M,hM,hm⟩ := polygon_gap hn hR A
  refine ⟨min r (marking hn hR).r,(M*C)^(1/(n:ℝ)),lt_min hr (marking hn hR).pos,
    by positivity,?_⟩
  intro P Q hp hq hx hy
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hx
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hy
  obtain ⟨hsp,hxp⟩ := hsmall P hp hp₁
  obtain ⟨hsq,hxq⟩ := hsmall Q hq hq₁
  have hg := hm P Q hp hq hp₂ hq₂ hxq hxp
  have hc := h _ hsq _ hsp
  rw [heat_congr t (body_realize hn hR hp hp₂) (body_realize hn hR hq hq₂)] at hc
  have hb : 0 ≤ heatError t P Q := norm_nonneg _
  exact pow_scale (gap_nonneg _ _) hb hC hM
    (hg.trans (mul_le_mul_of_nonneg_left hc hM.le))

end HeatSample
end Polygon

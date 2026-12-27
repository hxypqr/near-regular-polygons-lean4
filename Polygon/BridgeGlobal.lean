import Polygon.BridgeCorner

/-! The normalized boundary response is bounded on the open half
side without assuming polynomial growth of the boundary quotients. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Hinge Hinge.Tent Filter Topology MeasureTheory Clusters
variable {ν η A B C : ℝ} {q : ℝ → ℝ}

lemma Density.lower (h : Density q A B ν η) (hq : Weight q)
    (ha : 0 < A) (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 < s → s ≤ 1/2 → b*s^(2*(ν-1)) ≤ q s := by
  let R (u : ℝ) := q u / u^(2*(ν-1))
  have hc : ContinuousOn R (Icc η (1/2)) :=
    (hq.cont.mono (Icc_subset_Icc he.le le_rfl)).div
      (continuousOn_id.rpow_const fun _ hx => Or.inl (he.trans_le hx.1).ne')
      (fun _ hx => (rpow_pos_of_pos (he.trans_le hx.1) _).ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr he') hc
  have hp : 0 < R u :=
    div_pos (hq.pos _ (he.trans_le hu.1) hu.2) (rpow_pos_of_pos (he.trans_le hu.1) _)
  refine ⟨min A (R u),lt_min ha hp,fun s hs hs' => ?_⟩
  rcases le_total s η with h₁|h₁
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (h s hs h₁).1
  exact (le_div_iff₀ (by positivity : 0 < s^(2*(ν-1)))).mp ((min_le_right ..).trans (hm ⟨h₁,hs'⟩))

variable {n : ℕ} [NeZero n] {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
    {D : Excursion μ (Chord.slope n) E} {P : Joint D V} {g : ℕ → Boundary R → ℝ}
    {f : Boundary R → ℝ} {F : Folding R g f}

omit [NeZero n] [IsProbabilityMeasure μ] in
lemma Small.extend (h : Small D C ν η) (hν : 1 < ν) (he : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 0 < x →
      1 - tail μ D.X (x/√2) ≤ b*x^(2*(ν-1)) := by
  have hp : 0 < η^(2*(ν-1)) := by positivity
  refine ⟨max C ((η^(2*(ν-1)))⁻¹),lt_max_of_lt_right (inv_pos.mpr hp),fun x hx => ?_⟩
  rcases le_total x η with h₁|h₁
  · exact (h x hx h₁).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hr : 0 ≤ tail μ D.X (x/√2) := measureReal_nonneg
  refine (sub_le_self _ hr).trans ?_
  refine (inv_mul_cancel₀ hp.ne').symm.trans_le ?_
  exact mul_le_mul (le_max_right ..) (rpow_le_rpow he.le h₁ (by linarith)) hp.le
    (le_trans (inv_pos.mpr hp).le (le_max_right ..))

theorem Values.profile_bound (data : Values P F q) (hn : 3 ≤ n) (hR : Regular n R)
    (hq : Weight q) (density : Density q A B ν η) (ha : 0 < A)
    (small : Small D C ν η) (hν : 1 < ν) (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ t s : ℝ, 0 < t → 0 < s → s ≤ 1/2 →
      F.profile t s ≤ b*t^(1-ν) := by
  obtain ⟨a,ha',hl⟩ := density.lower hq ha he he'
  obtain ⟨c,hc,hu⟩ := small.extend hν he
  refine ⟨c/a,by positivity,fun t s ht hs hs' => ?_⟩
  have hh := hu (s/√t) (by positivity)
  rw [power_rescale hs ht,div_div,mul_comm (√t),← sqrt_mul (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (hq.pos s hs hs')
  refine ((data.one_wall hn hR ht hs (by linarith)).trans hh).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl s hs hs') (by positivity))
  field_simp
  exact le_rfl

end Polygon.SideKernel

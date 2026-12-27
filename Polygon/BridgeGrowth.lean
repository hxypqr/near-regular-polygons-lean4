import Polygon.BridgeSums

/-! A reciprocal-time estimate on each entire eigenspace. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Hinge Hinge.Tent Filter Topology MeasureTheory Clusters

lemma reciprocal {x b u ν : ℝ} (hx : 0 < x)
    (h : 4*π*(x⁻¹)^2*exp (-(x⁻¹)*x)*u ≤ b*(x⁻¹)^(1-ν)) :
    u ≤ b / (4*π*exp (-1)) * x^(1+ν) := by
  rw [neg_mul,inv_mul_cancel₀ hx.ne',inv_rpow hx.le,← Real.rpow_neg hx.le,
    neg_sub,Real.rpow_sub hx,rpow_one] at h
  rw [Real.rpow_add hx,rpow_one]
  field_simp at h ⊢
  linarith

variable {n : ℕ} [NeZero n] {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
    {D : Excursion μ (Chord.slope n) E} {P : Joint D V} {g : ℕ → Boundary R → ℝ}
    {f : Boundary R → ℝ} {F : Folding R g f} {q : ℝ → ℝ}

theorem Values.power (data : Values P F q) (hn : 3 ≤ n) (hR : Regular n R)
    (hq : Weight q) (hc : ∀ j, Continuous (g j))
    {A B C ν η : ℝ} (density : Density q A B ν η) (ha : 0 < A)
    (small : Small D C ν η) (hν : 1 < ν) (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ j x, (g j x)^2 ≤ c*(eigen R j)^(1+ν) := by
  obtain ⟨b,hb,h⟩ := data.profile_bound hn hR hq density ha small hν he he'
  refine ⟨b / (4*π*exp (-1)),by positivity,?_⟩
  intro j x
  have hj := (first_positive R).trans_le (eigen_ordered R (Nat.zero_le j))
  exact reciprocal hj (data.term hq hc (inv_pos.mpr hj)
    (fun s hs hs' => h _ s (inv_pos.mpr hj) hs hs') j x)

end Polygon.SideKernel

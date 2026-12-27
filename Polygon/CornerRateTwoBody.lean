import Polygon.CornerRateExternal

/-! Two-area estimates for an erosion. Support monotonicity is
needed only in directions representing the first argument.
All geometric laws concern ordinary Minkowski addition. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

/-- The standard planar mixed-area results used by the finite-difference
argument. The last field is the surface-area representation in its
monotone form for a set given by supporting half-planes. -/
structure PlaneAreas : Prop where
  polynomial : AreaPolynomial
  minkowski : ∀ ⦃X Y : Set Plane⦄, Figure X → Figure Y →
    4 * volume.real X * volume.real Y ≤ crossArea X Y ^ 2
  by_support : ∀ ⦃X Y Z : Set Plane⦄ ⦃T : Set ℝ⦄, Figure X → Figure Y → Figure Z →
    normalOuter T X = X → (∀ t ∈ T, support Y t ≤ support Z t) →
      crossArea X Y ≤ crossArea X Z

variable {X Y E W H : Set Plane} {K : Body} {T : Set ℝ} {s t r : ℝ} {c : Plane}

namespace PlaneAreas
variable (P : PlaneAreas)
include P

lemma volume_mono (hx : Figure X) (hy : Figure Y) (hp : 0 < volume.real X)
    (h0 : 0 ≤ crossArea X Y) (h : crossArea X Y ≤ crossArea X X) :
    volume.real Y ≤ volume.real X := by
  have he := (P.minkowski hx hy).trans (pow_le_pow_left₀ h0 h 2)
  rw [crossArea_self hx] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

lemma cross_eq (he : Figure E) (hh : Figure H) (hw : Figure (normalOuter T H))
    (ht : normalOuter T E = E) :
    crossArea E (normalOuter T H) = crossArea E H := by
  refine le_antisymm (P.by_support he hw hh ht ?_) (P.by_support he hh hw ht ?_)
  · exact fun _ ht' => (hh.support_outer ht').le
  · exact fun _ ht' => (hh.support_outer ht').ge

lemma nonnegative (hx : Figure X) (hy : Figure Y) :
    0 ≤ crossArea X Y := by
  obtain ⟨x,hx'⟩ := hx.nonempty
  have hs : Figure ({x} : Set Plane) :=
    ⟨isCompact_singleton,convex_singleton _,singleton_nonempty _⟩
  have he := P.polynomial.mono hs hx hy (singleton_subset_iff.mpr hx')
  have hz : crossArea {x} Y = 0 := by
    have h : ({x} : Set Plane)+Y = (fun y => y+(-x)) ⁻¹' Y := by
      ext y
      rw [Set.mem_add,mem_preimage]
      constructor
      · rintro ⟨u,hu,v,hv,rfl⟩
        have he : u = x := hu
        rwa [he,add_comm x,add_assoc,add_neg_cancel,add_zero]
      intro h'
      exact ⟨x,rfl,_,h',by abel⟩
    rw [crossArea,h,Measure.real_def,measure_preimage_add_right]
    simp [Measure.real_def]
  exact hz.ge.trans he

/-- Compare any body whose support is bounded at the selected
normals with the Minkowski sum of the two outer approximants. -/
lemma volume_sum (he : Figure E) (hw : Figure W) (hy : Figure Y)
    (hpos : 0 < volume.real E) (hzero : 0 ∈ W) (hs : 0 ≤ s)
    (het : normalOuter T E = E) (hwt : normalOuter T W = W)
    (hle : ∀ θ ∈ T, support Y θ ≤ support E θ + s * support W θ) :
    volume.real Y ≤ volume.real (E+s • W) := by
  have hx := he.add (hw.smul s)
  have hp : 0 < volume.real (E+s • W) := by
    apply hpos.trans_le
    apply measureReal_mono _ hx.compact.measure_ne_top
    intro x hx'
    simpa using Set.add_mem_add hx' (show s • (0:Plane) ∈ s • W from
      Set.mem_smul_set.mpr ⟨_,hzero,rfl⟩)
  have h (θ) (ht : θ ∈ T) : support Y θ ≤ support (E+s • W) θ := by
    rw [support_sum he hw hs]
    exact hle _ ht
  apply P.volume_mono hx hy hp (P.nonnegative hx hy)
  rw [P.polynomial.additive he (hw.smul s) hy,P.polynomial.additive he (hw.smul s) hx,
    P.polynomial.scale hw hy hs,P.polynomial.scale hw hx hs]
  exact add_le_add (P.by_support he hy hx het h)
    (mul_le_mul_of_nonneg_left (P.by_support hw hy hx hwt h) hs)

/-- The upper error bound follows without differentiating areas. -/
lemma upper (hx : Figure X) (he : Figure E) (hh : Figure H)
    (hw : Figure (normalOuter T H)) (hs : 0 ≤ s)
    (het : normalOuter T E = E) (hsub : E+s • H ⊆ X)
    (hsel : ∀ θ ∈ T, support X θ = support E θ + s*support H θ) :
    volume.real E - volume.real X + s*crossArea X H ≤
      s^2 * volume.real (normalOuter T H) := by
  let W := normalOuter T H
  have h₁ := P.polynomial.mono (he.add (hh.smul s)) hx hx hsub
  have h₂ := P.polynomial.mono (he.add (hh.smul s)) hx he hsub
  rw [P.polynomial.additive he (hh.smul s) hx,P.polynomial.scale hh hx hs,
    crossArea_comm H X,crossArea_self hx,crossArea_comm E X] at h₁
  rw [P.polynomial.additive he (hh.smul s) he,P.polynomial.scale hh he hs,
    crossArea_comm H E,crossArea_self he] at h₂
  have h₃ : crossArea W X ≤ crossArea W (E+s • W) := by
    apply P.by_support hw hx (he.add (hw.smul s)) (hh.represented_outer T)
    intro θ hθ
    rw [support_sum he hw hs,hsel θ hθ]
    exact le_of_eq (by rw [show support W θ = _ from hh.support_outer hθ])
  rw [crossArea_comm W (E+s • W),P.polynomial.additive he (hw.smul s) hw,
    P.polynomial.scale hw hw hs,crossArea_self hw,crossArea_comm W X] at h₃
  have h₄ := P.polynomial.mono hh hw hx (hh.inside_outer T)
  rw [crossArea_comm H X,crossArea_comm W X] at h₄
  rw [show crossArea E W = crossArea E H from P.cross_eq he hh hw het] at h₃
  change _ ≤ s^2 * volume.real W
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (h₄.trans h₃) hs]

end PlaneAreas
end Polygon.CornerRate

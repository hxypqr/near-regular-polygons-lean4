import Polygon.CornerRateLocal

/-! A nontrivial exposed face has a regular supporting direction,
including when the entire figure is a segment. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {X : Set Plane} {x y : Plane} {θ : ℝ}

lemma facet_regular (hX : Figure X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (hx' : face θ x = support X θ) (hy' : face θ y = support X θ) :
    RegularNormal X θ := by
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz : z ∈ X := hX.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have he (t) : face t z = (1/2)*face t x + (1/2)*face t y := by
    unfold z
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have eq (t) (h : face t z = support X t) : face t x = face t y := by
    linarith only [h,he t,hX.bound t x hx,hX.bound t y hy]
  refine normal_of_smooth hz (by rw [he,hx',hy']; ring) ?_
  rintro ⟨_,a,b,h,ha,hb⟩
  exact hne (pair_injective h (eq a ha) (eq b hb))

lemma bad_unique (hX : Figure X) (hθ : ¬ RegularNormal X θ) :
    ∃ x ∈ nonsmooth X, θ ∈ singleContact X x := by
  obtain ⟨x,hx,he,_⟩ := support_max hX.compact hX.nonempty θ
  refine ⟨x,?_,?_⟩
  · by_contra h
    exact hθ (normal_of_smooth hx he h)
  intro y hy hy'
  by_contra hn
  exact hθ (facet_regular hX hy hx hn hy' he)

end Polygon.CornerRate

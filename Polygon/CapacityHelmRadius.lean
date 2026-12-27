import Polygon.Basic

/-! Selecting the common averaging radius for nearby points. Near a
boundary point use half the distance to the complement. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set

def Decay (U : Set Plane) (D : ℝ) (f : Plane → ℝ) (p : Plane) : Prop :=
  ‖f p‖ ≤ D ∧ ∀ q ∉ U, ‖f p‖ ≤ D * dist p q

lemma radius {U : Set Plane} {D : ℝ} {f : Plane → ℝ} {x y : Plane}
    (ho : IsOpen U) (hD : 0 ≤ D) (hf : ∀ᵐ p ∂volume, Decay U D f p)
    (hx : Decay U D f x) (hy : Decay U D f y) :
    dist (f x) (f y) ≤ 9*D*dist x y ∨
      ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ closedBall x R ∪ closedBall y R ⊆ U ∧
        ∀ᵐ p ∂volume, p ∈ closedBall x R ∪ closedBall y R → ‖f p‖ ≤ 4*D*R := by
  by_cases h : ∃ p ∉ U, dist x p ≤ 4*dist x y
  · obtain ⟨p,hp,hp'⟩ := h
    left
    rw [dist_eq_norm]
    have hs : dist y p ≤ 5*dist x y := by
      linarith [dist_triangle y x p,dist_comm y x]
    refine (norm_sub_le _ _).trans ((add_le_add (hx.2 p hp) (hy.2 p hp)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hs hD,mul_le_mul_of_nonneg_left hp' hD]
  push Not at h
  right
  by_cases hs : Uᶜ.Nonempty
  · obtain ⟨z,hz,he⟩ := ho.isClosed_compl.exists_infDist_eq_dist hs x
    have hz' := h z hz
    have hd := dist_nonneg (x := x) (y := y)
    let R := min 1 (dist x z/2)
    have hr : 0 < R := lt_min zero_lt_one (by linarith)
    refine ⟨R,hr,min_le_left _ _,?_,?_⟩
    · intro p hp
      have hp' : dist x p ≤ R + dist x y := by
        rcases hp with hp|hp
        · rw [dist_comm]
          exact (mem_closedBall.mp hp).trans (le_add_of_nonneg_right hd)
        linarith [mem_closedBall.mp hp,dist_triangle p y x,dist_comm x p,dist_comm y x]
      by_contra hp''
      have he' := infDist_le_dist_of_mem (x := x) (show p ∈ Uᶜ from hp'')
      have hR : R ≤ dist x z / 2 := min_le_right _ _
      linarith
    filter_upwards [hf] with p hp hp'
    rcases le_total 1 (dist x z/2) with hR|hR
    · rw [show R = 1 from min_eq_left hR]
      linarith [hp.1]
    have hs : dist p z ≤ 4*R := by
      have hR' : R = dist x z/2 := min_eq_right hR
      rcases hp' with hp'|hp'
      · linarith [mem_closedBall.mp hp',dist_triangle p x z]
      linarith [mem_closedBall.mp hp',dist_triangle p y z,dist_triangle y x z,dist_comm x y]
    refine (hp.2 z hz).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hD]
  refine ⟨1,one_pos,le_rfl,fun p _ => by_contra fun h => hs ⟨p,h⟩,?_⟩
  filter_upwards [hf] with p hp _
  linarith [hp.1]

end Polygon.Strict.Helm

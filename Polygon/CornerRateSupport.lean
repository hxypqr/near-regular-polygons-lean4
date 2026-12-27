import Polygon.CornerRateFaces
import Polygon.Tangential

/-! Support numbers and contacts for a compact path. All side
coordinates use the explicit unit normals from Tangential. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Metric Tangential

def support (H : Set Plane) (θ : ℝ) := sSup (face θ '' H)

def tangent (θ : ℝ) := face (θ+π/2)

variable {H : Set Plane} {θ δ ε R : ℝ} {c : Plane}

lemma frame_norm (θ : ℝ) (x : Plane) :
    (tangent θ x)^2 + (face θ x)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [tangent,face,LinearMap.coe_mk, AddHom.coe_mk,cos_add_pi_div_two,sin_add_pi_div_two]
  linear_combination ((x 0)^2 + (x 1)^2) * sin_sq_add_cos_sq θ

lemma turn_right (θ δ : ℝ) (x : Plane) :
    face (θ+δ) x = tangent θ x * sin δ + face θ x * cos δ := by
  simp only [tangent,face,LinearMap.coe_mk,AddHom.coe_mk,
    cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
  ring

lemma turn_left (θ δ : ℝ) (x : Plane) :
    face (θ-δ) x = -tangent θ x * sin δ + face θ x * cos δ := by
  rw [sub_eq_add_neg,turn_right,sin_neg,cos_neg]
  ring

lemma support_max (hc : IsCompact H) (hne : H.Nonempty) (θ : ℝ) :
    ∃ y ∈ H, face θ y = support H θ ∧ ∀ x ∈ H, face θ x ≤ support H θ := by
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne
    (face θ).continuous_of_finiteDimensional.continuousOn
  have he : IsGreatest (face θ '' H) (face θ y) := by
    refine ⟨mem_image_of_mem _ hy,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmax hx
  exact ⟨y,hy,he.csSup_eq.symm,fun x hx => (hmax hx).trans_eq he.csSup_eq.symm⟩

lemma support_le (hc : IsCompact H) (hne : H.Nonempty) (θ : ℝ)
    (hs : H ⊆ closedBall 0 R) : ‖support H θ‖ ≤ R := by
  obtain ⟨y,hy,he,_⟩ := support_max hc hne θ
  have hh := mem_closedBall.mp (hs hy)
  rw [dist_zero_right] at hh
  apply le_trans _ hh
  rw [← he,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  linarith only [frame_norm θ y,sq_nonneg (tangent θ y)]

lemma support_hull (hc : IsCompact H) (hne : H.Nonempty) (θ : ℝ) :
    support (convexHull ℝ H) θ = support H θ := by
  obtain ⟨y,hy,he,hub⟩ := support_max hc hne θ
  apply IsGreatest.csSup_eq
  refine ⟨⟨y,subset_convexHull ℝ _ hy,he⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hs : H ⊆ {p | face θ p ≤ support H θ} := fun _ h => hub _ h
  exact convexHull_min hs (convex_halfSpace_le (face θ).isLinear _) hx

/-- Tangential coordinate of the intersection of two support lines. -/
def edgeOffset (h : ℝ → ℝ) (θ φ δ : ℝ) := (h φ - h θ * cos δ) / sin δ

def edgeWidth (h : ℝ → ℝ) (θ δ ε : ℝ) :=
  edgeOffset h θ (θ+ε) ε + edgeOffset h θ (θ-δ) δ

private lemma endpoint_contact (hc : IsCompact H) (hne : H.Nonempty)
    (hR : 0 ≤ R) (hs : H ⊆ closedBall c R) (hd : 0 < δ) (hd' : δ < π)
    (φ : ℝ) (l : Plane →ₗ[ℝ] ℝ)
    (hn : ∀ x, (l x)^2 + (face θ x)^2 = ‖x‖^2)
    (ht : ∀ x, face φ x = l x * sin δ + face θ x * cos δ) :
    EndSupport R δ (edgeOffset (support H) θ φ δ - l c) := by
  obtain ⟨x,hx,hex,hmax⟩ := support_max hc hne θ
  obtain ⟨y,hy,hey,_⟩ := support_max hc hne φ
  have hdisk (z : Plane) (hz : z ∈ H) : (l (z-c))^2 + (face θ (z-c))^2 ≤ R^2 := by
    rw [hn,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (hs hz)) _
  refine ⟨hd,hd',l (y-c),face θ (y-c),face θ (x-c),hdisk _ hy,?_,?_,?_⟩
  · rw [map_sub,map_sub,hex]
    exact sub_le_sub (hmax _ hy) le_rfl
  · exact le_of_sq_le_sq (by linarith only [hdisk _ hx,sq_nonneg (l (x-c))]) hR
  · have hsin := (sin_pos_of_pos_of_lt_pi hd hd').ne'
    rw [sub_mul,edgeOffset,div_mul_cancel₀ _ hsin,map_sub,map_sub,map_sub,hex,← hey,ht]
    exact le_of_eq (by ring)

/-- The width computed from adjacent support numbers satisfies the
translated-disk contact hypothesis in the exactness criterion. -/
theorem support_contacts (hc : IsCompact H) (hne : H.Nonempty)
    (hR : 0 ≤ R) (hs : H ⊆ closedBall c R)
    (hd : δ ∈ Ioo 0 π) (he : ε ∈ Ioo 0 π) (θ : ℝ) :
    Face R δ ε (edgeWidth (support H) θ δ ε) := by
  have h₁ := endpoint_contact hc hne hR hs he.1 he.2 _ (tangent θ)
    (frame_norm θ) (turn_right θ ε)
  have h₂ := endpoint_contact hc hne hR hs hd.1 hd.2 (θ-δ) (-tangent θ)
    (θ:=θ) (by intro x; simp only [LinearMap.neg_apply,neg_sq,frame_norm]) (turn_left θ δ)
  refine ⟨_,_,?_,h₂,h₁⟩
  rw [edgeWidth,LinearMap.neg_apply]
  ring

theorem width_nonneg (hc : IsCompact H) (hne : H.Nonempty)
    (hd : δ ∈ Ioo 0 π) (he : ε ∈ Ioo 0 π) (θ : ℝ) :
    0 ≤ edgeWidth (support H) θ δ ε := by
  obtain ⟨x,hx,hex,_⟩ := support_max hc hne θ
  have h₁ := (support_max hc hne (θ+ε)).choose_spec.2.2 x hx
  have h₂ := (support_max hc hne (θ-δ)).choose_spec.2.2 x hx
  rw [turn_right,hex] at h₁
  rw [turn_left,hex] at h₂
  have hr : tangent θ x ≤ edgeOffset (support H) θ (θ+ε) ε := by
    rw [edgeOffset,le_div_iff₀ (sin_pos_of_pos_of_lt_pi he.1 he.2)]
    linarith
  have hl : -tangent θ x ≤ edgeOffset (support H) θ (θ-δ) δ := by
    rw [edgeOffset,le_div_iff₀ (sin_pos_of_pos_of_lt_pi hd.1 hd.2)]
    linarith
  unfold edgeWidth
  linarith

end Polygon.CornerRate

import Polygon.CornerRateContact

/-! Compactness and representation of the two sets occurring in
the finite-scale mixed-area estimate. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Y H : Set Plane} {K : Body} {T : Set ℝ} {s t r R : ℝ} {c : Plane}

lemma erode_nested (hH : Figure H) (h0 : 0 ∈ H) (ht : 0 ≤ t) (hts : t ≤ s) :
    erode K.pts s H ⊆ erode K.pts t H := by
  intro x hx y hy
  by_cases hs : s = 0
  · have he := le_antisymm (hts.trans_eq hs) ht
    rw [he,← hs]
    exact hx _ hy
  have hp : 0 < s := (ht.trans hts).lt_of_ne (Ne.symm hs)
  have h : (t/s) • y ∈ H := by
    have hle : t/s ≤ 1 := (div_le_one hp).mpr hts
    simpa using hH.convex hy h0 (div_nonneg ht hp.le) (sub_nonneg.mpr hle)
      (show t/s + (1-t/s) = 1 by ring)
  simpa only [smul_smul,mul_div_cancel₀ _ hs] using hx _ h

lemma erode_subset (K : Body) (h0 : 0 ∈ H) (s : ℝ) : erode K.pts s H ⊆ K.pts :=
  fun _ h => by simpa using h 0 h0

lemma erode_figure (K : Body) (h0 : 0 ∈ H) (hs : (erode K.pts s H).Nonempty) :
    Figure (erode K.pts s H) := by
  refine ⟨K.compact.of_isClosed_subset ?_ (erode_subset K h0 _),Erosion.convex K s H,hs⟩
  have h : erode K.pts s H = ⋂ y ∈ H, {x : Plane | x+s • y ∈ K.pts} := by
    ext x
    simp [erode]
  rw [h]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    K.compact.isClosed.preimage (continuous_id.add continuous_const)

lemma Figure.support_outer (hX : Figure X) {θ : ℝ} (ht : θ ∈ T) :
    support (normalOuter T X) θ = support X θ := by
  obtain ⟨x,hx,he,_⟩ := support_max hX.compact hX.nonempty θ
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hX.inside_outer T hx,he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy _ ht

lemma Figure.represented_outer (hX : Figure X) (T : Set ℝ) :
    normalOuter T (normalOuter T X) = normalOuter T X := by
  ext x
  change (∀ t ∈ T, face t x ≤ support (normalOuter T X) t) ↔
    ∀ t ∈ T, face t x ≤ support X t
  exact forall_congr' fun _ => forall_congr' fun ht => by rw [hX.support_outer ht]

lemma contacts_represent (hK : Described K) (hH : Figure H) (ht : 0 ≤ t)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r) :
    normalOuter (contacts K H t) (erode K.pts t H) = erode K.pts t H := by
  ext x
  conv_rhs => rw [contacts_capture hK hH ht hin hr]
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro hθ
  rw [show support (erode K.pts t H) θ = _ from hθ]

lemma contacts_cover (hK : Described K) (hH : Figure H) (h0 : 0 ∈ H) (ht : 0 ≤ t)
    (hin : closedBall c r ⊆ erode K.pts t H) (hr : 0 < r)
    (hout : K.pts ⊆ ball c R) (hR : 0 < R) : Covers (R/r) (contacts K H t) := by
  intro x hx
  have hx' := norm_pos_iff.mpr hx
  let a := R/‖x‖
  have ha : 0 < a := div_pos hR hx'
  have hnot : c+a • x ∉ erode K.pts t H := by
    intro hy
    have hh := hout (erode_subset K h0 t hy)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
      show a*‖x‖ = R from div_mul_cancel₀ _ hx'.ne'] at hh
    exact lt_irrefl R hh
  rw [contacts_capture hK hH ht hin hr,mem_setOf_eq] at hnot
  push Not at hnot
  obtain ⟨u,hu,hh⟩ := hnot
  rw [map_add,map_smul,smul_eq_mul] at hh
  have hb : r ≤ a * face u x := by linarith only [hh,erode_margin hH hin hr u]
  refine ⟨u,hu,?_⟩
  unfold a at hb
  field_simp at hb ⊢
  linarith only [hb]

lemma Figure.outer (hH : Figure H) (hv : Covers R T) (hR : 0 < R) :
    Figure (normalOuter T H) := by
  have hb := hv.enclosure hR hH.compact hH.nonempty (boxRadius_nonneg H)
    (boxRadius_contains hH.compact)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset (normalOuter_closed _ _) hb,?_,
    hH.nonempty.mono (hH.inside_outer T)⟩
  intro x hx y hy a b ha hb hab t ht
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx t ht) ha)
    (mul_le_mul_of_nonneg_left (hy t ht) hb)).trans_eq ?_
  rw [← add_mul,hab,one_mul]

end Polygon.CornerRate

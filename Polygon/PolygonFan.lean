import Polygon.PolygonFacet

/-! # Counting the recorded directions of a finite hull

For each direction take the last maximizing vertex in the positive
tangent direction. Two distinct normals cannot have the same last vertex. -/
noncomputable section
namespace Polygon.CornerRate.Polytope
open Set Real MeasureTheory Tangential

variable {K : Body} {V : Finset Plane} {a b : ℝ} {x : Plane}

structure Last (V : Finset Plane) (a : ℝ) (x : Plane) : Prop where
  mem : x ∈ V
  max : ∀ y ∈ V, face a y ≤ face a x
  last : ∀ y ∈ V, face a y = face a x → face (a+π/2) y ≤ face (a+π/2) x
  other : ∃ y ∈ V, y ≠ x ∧ face a y = face a x

lemma last_exists (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    {D : AreaMeasure K.pts} {S : Set ℝ} (recS : Recorded D S) (ht : a ∈ S) :
    ∃ x, Last V a x := by
  classical
  have hV : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.coe_empty,convexHull_empty] at hh
    exact K.nonempty.ne_empty hh.symm
  let T := V.filter (fun y => face a y = support K.pts a)
  have hT : T.Nonempty := by
    obtain ⟨y,hy,he⟩ := Finset.exists_max_image V (fun y => face a y) hV
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,support_of_max hh hy he⟩⟩
  obtain ⟨x,hx,hu⟩ := Finset.exists_max_image T (fun y => face (a+π/2) y) hT
  obtain ⟨hx',he⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hx',?_,?_,recorded_tie hh recS ht hx' he⟩
  · intro y hy
    exact ((figure_body K).bound a y (hh ▸ subset_convexHull ℝ (↑V : Set Plane)
      (show y ∈ (↑V : Set Plane) from hy))).trans_eq he.symm
  · intro y hy he'
    exact hu y (Finset.mem_filter.mpr ⟨hy,he'.trans he⟩)

lemma Last.strict (h : Last V a x) :
    ∃ y ∈ V, face a y = face a x ∧ face (a+π/2) y < face (a+π/2) x := by
  obtain ⟨y,hy,hne,he⟩ := h.other
  have hs : 0 < sin (a+π/2-a) := by rw [add_sub_cancel_left,sin_pi_div_two]; norm_num
  exact ⟨y,hy,he,(h.last y hy he).lt_of_ne (fun ht => hne (pair_injective hs he ht))⟩

lemma along {y : Plane} (he : face a y = face a x) (b : ℝ) :
    face b y - face b x = sin (b-a) * (face (a+π/2) y - face (a+π/2) x) := by
  simp only [face,LinearMap.coe_mk,AddHom.coe_mk,sin_sub,cos_add_pi_div_two,
    sin_add_pi_div_two] at he ⊢
  linear_combination (cos b * cos a + sin b * sin a) * he -
    (cos b * (y 0-x 0) + sin b * (y 1-x 1)) * Real.sin_sq_add_cos_sq a

lemma Last.nonneg (h : Last V a x) (k : Last V b x) : 0 ≤ sin (b-a) := by
  obtain ⟨y,hy,he,ht⟩ := h.strict
  by_contra! hs
  have hp := mul_pos_of_neg_of_neg hs (sub_neg.mpr ht)
  rw [← along he] at hp
  exact (not_lt_of_ge (k.max y hy)) (sub_pos.mp hp)

lemma Last.coincide (h : Last V a x) (k : Last V b x) : cos (b-a) = 1 := by
  have hs := h.nonneg k
  have hs' := k.nonneg h
  rw [← neg_sub b a,sin_neg] at hs'
  have hz : sin (b-a) = 0 := by linarith
  obtain ⟨y,hy,he,ht⟩ := h.strict
  have hb : face b y = face b x := sub_eq_zero.mp (by rw [along he,hz,zero_mul])
  have hcos : 0 ≤ cos (b-a) := by
    by_contra! hn
    have hp := mul_pos_of_neg_of_neg hn (sub_neg.mpr ht)
    rw [← sin_add_pi_div_two,show b-a+π/2 = b+π/2-a by ring,← along he] at hp
    exact (not_lt_of_ge (k.last y hy hb)) (sub_pos.mp hp)
  nlinarith [Real.sin_sq_add_cos_sq (b-a)]

theorem fan_card {m : ℕ} {θ δ : Fin m → ℝ} (F : Cyclic θ δ)
    (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    {D : AreaMeasure K.pts} {S : Set ℝ} (recS : Recorded D S) (ht : ∀ i, θ i ∈ S) :
    m ≤ V.card := by
  choose x hx using fun i => last_exists hh recS (ht i)
  have hi : Function.Injective x := by
    intro i j he
    by_contra h
    have h' := hx j
    rw [← he] at h'
    exact F.separated h ((h').coincide (hx i))
  simpa using Finset.card_le_card_of_injOn x
    (s := (Finset.univ : Finset (Fin m))) (t := V) (fun i _ => (hx i).mem) hi.injOn

end Polygon.CornerRate.Polytope

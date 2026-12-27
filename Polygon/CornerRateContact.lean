import Polygon.CornerRateActive
import Polygon.CornerRateMixedPlane

/-! Contacts of a nondegenerate erosion. Maximizing a normalized
constraint on a compact angular interval gives a contact normal
separating any exterior point. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X Y H : Set Plane} {K : Body} {T : Set ℝ} {s t r : ℝ} {c : Plane}

lemma Figure.bound (h : Figure X) (θ : ℝ) (x : Plane) (hx : x ∈ X) :
    face θ x ≤ CornerRate.support X θ :=
  (support_max h.compact h.nonempty θ).choose_spec.2.2 _ hx

lemma Figure.inside_outer (h : Figure X) (T : Set ℝ) : X ⊆ normalOuter T X :=
  fun x hx θ _ => h.bound θ x hx

lemma support_sum (hX : Figure X) (hY : Figure Y) (hs : 0 ≤ s) (θ : ℝ) :
    support (X+s • Y) θ = support X θ + s * support Y θ := by
  obtain ⟨x,hx,he,h⟩ := support_max hX.compact hX.nonempty θ
  obtain ⟨y,hy,he',h'⟩ := support_max hY.compact hY.nonempty θ
  apply IsGreatest.csSup_eq
  refine ⟨⟨x+s • y,Set.add_mem_add hx (Set.mem_smul_set.mpr ⟨_,hy,rfl⟩),?_⟩,?_⟩
  · rw [map_add,map_smul,smul_eq_mul,he,he']
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hz
  obtain ⟨b,hbY,rfl⟩ := Set.mem_smul_set.mp hb
  rw [map_add,map_smul,smul_eq_mul]
  exact add_le_add (h a ha) (mul_le_mul_of_nonneg_left (h' b hbY) hs)

/-- Representation by the full angular interval. -/
def Described (K : Body) := normalOuter (Icc 0 (2*π)) K.pts = K.pts

lemma erode_half (hH : Figure H) (x : Plane) (hx : x ∈ erode K.pts s H)
    (θ : ℝ) : face θ x ≤ support K.pts θ - s*support H θ := by
  obtain ⟨y,hy,he,_⟩ := support_max hH.compact hH.nonempty θ
  have h := (figure_body K).bound θ _ (hx y hy)
  rw [map_add,map_smul,smul_eq_mul,he] at h
  exact le_sub_iff_add_le.mpr h

lemma erode_of_half (hK : Described K) (hH : Figure H) (hs : 0 ≤ s) (x : Plane)
    (hx : ∀ θ ∈ Icc 0 (2*π), face θ x ≤ support K.pts θ - s * support H θ) :
    x ∈ erode K.pts s H := by
  intro y hy
  rw [← show normalOuter (Icc 0 (2*π)) K.pts = K.pts from hK]
  intro θ hθ
  rw [map_add,map_smul,smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hH.bound θ y hy) hs)).trans
    (le_sub_iff_add_le.mp (hx θ hθ))

def contacts (K : Body) (H : Set Plane) (s : ℝ) :=
  {θ | support (erode K.pts s H) θ = support K.pts θ - s*support H θ}

lemma erode_margin (hH : Figure H)
    (hin : closedBall c r ⊆ erode K.pts s H) (hr : 0 < r) (θ : ℝ) :
    r ≤ support K.pts θ - s*support H θ - face θ c := by
  have hm := erode_half hH _ (hin (show c + ray r θ ∈ closedBall c r by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,ray_norm hr.le])) θ
  rw [map_add,Tangential.eval,sub_self,cos_zero,mul_one] at hm
  linarith only [hm]

set_option maxHeartbeats 600000 in
lemma contacts_capture (hK : Described K) (hH : Figure H) (hs : 0 ≤ s)
    (hin : closedBall c r ⊆ erode K.pts s H) (hr : 0 < r) :
    erode K.pts s H =
      {x | ∀ θ ∈ contacts K H s, face θ x ≤ support K.pts θ - s*support H θ} := by
  apply Subset.antisymm
  · exact fun x hx t _ => erode_half hH x hx t
  intro x hx
  let b := fun θ => support K.pts θ - s*support H θ - face θ c
  let f := fun θ => face θ (x-c) / b θ
  have hb (θ) : 0 < b θ := hr.trans_le (erode_margin hH hin hr θ)
  have hf (a : Plane) : Continuous (fun θ => face θ a) := by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have hc : Continuous f := (hf _).div
    (((support_continuous K.compact).sub
      (continuous_const.mul (support_continuous hH.compact))).sub (hf _)) (fun t => (hb t).ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by positivity : 0 ≤ 2*π)) hc.continuousOn
  have hmax (θ) (hθ : θ ∈ Icc 0 (2*π)) : face θ (x-c) ≤ f u * b θ :=
    (div_le_iff₀ (hb θ)).mp (hm hθ)
  apply erode_of_half hK hH hs
  intro θ hθ
  by_cases h : f u ≤ 1
  · have h' := (hmax θ hθ).trans (mul_le_of_le_one_left (hb θ).le h)
    rw [map_sub] at h'
    exact sub_le_sub_iff_right (face θ c) |>.mp h'
  have hp := zero_lt_one.trans (not_le.mp h)
  let z := c+(f u)⁻¹ • (x-c)
  have hz : z ∈ erode K.pts s H := by
    apply erode_of_half hK hH hs
    intro a ha
    unfold z
    rw [map_add,map_smul,smul_eq_mul,add_comm,← le_sub_iff_add_le,inv_mul_le_iff₀ hp]
    exact hmax a ha
  have he : face u z = support K.pts u - s*support H u := by
    unfold z
    rw [map_add,map_smul,smul_eq_mul,add_comm,← eq_sub_iff_add_eq]
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    exact (div_eq_iff (hb u).ne').mp rfl
  have ht : u ∈ contacts K H s := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨z,hz,he⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact erode_half hH y hy _
  have h' : f u ≤ 1 := by
    unfold f
    rw [div_le_iff₀ (hb u),one_mul,map_sub]
    exact sub_le_sub (hx u ht) le_rfl
  exact (h h').elim

end Polygon.CornerRate

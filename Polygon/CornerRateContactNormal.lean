import Polygon.CornerRatePlanar

/-! A regular support direction occurs in the closure of every
representing system of normals. The argument allows a second,
opposite normal at points in the interior of a segment. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {X Y : Set Plane} {T : Set ℝ} {θ : ℝ}

lemma equivalent_angle (θ φ : ℝ) :
    ∃ t ∈ Icc (θ-π) (θ+π), face t = face φ := by
  have hp : 0 < 2*π := by positivity
  let a := toIcoMod hp (θ-π) φ
  have hper : Function.Periodic face (2*π) := Cyclic.face_periodic
  have ha : face a = face φ := by
    have h := hper.zsmul (toIcoDiv hp (θ-π) φ) (toIcoMod hp (θ-π) φ)
    rw [toIcoMod_add_toIcoDiv_zsmul] at h
    exact h.symm
  have hi : a ∈ Ico (θ-π) (θ-π+2*π) := toIcoMod_mem_Ico hp _ _
  exact ⟨a,⟨hi.1,by linarith only [hi.2]⟩,ha⟩

/-- At a regular contact the only possible additional support normal
is the opposite one. -/
def RegularNormal (X : Set Plane) (θ : ℝ) :=
  ∃ x ∈ X, face θ x = support X θ ∧ ∀ φ : ℝ, face φ x = support X φ →
    face φ = face θ ∨ face φ = -face θ

lemma face_support_congr {u v : ℝ} (he : face u = face v) (X : Set Plane) :
    support X u = support X v := by
  rw [support,support,he]

lemma regular_margin_direction (hX : Figure X) (hθ : RegularNormal X θ)
    (hne : θ ∉ closure (saturate T)) :
    ∃ x : Plane, x ∈ normalOuter T X ∧ support X θ < face θ x := by
  obtain ⟨x,hx,he,hu⟩ := hθ
  let D := Icc (θ-π) (θ+π) ∩ closure (saturate T) ∩
    {t | 0 ≤ face t (ray 1 θ)}
  have hc (y : Plane) : Continuous (fun t => face t y) := by
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
  have hd : IsCompact D := (isCompact_Icc.inter_right isClosed_closure).inter_right
    (isClosed_le continuous_const (hc _))
  have hstrict (t) (ht : t ∈ D) : face t x < support X t := by
    refine lt_of_le_of_ne (hX.bound _ _ hx) ?_
    intro h
    rcases hu t h with h'|h'
    · have hcos := LinearMap.congr_fun h' (ray 1 θ)
      simp only [Tangential.eval,one_mul,sub_self,cos_zero] at hcos
      have hdist : |t-θ| ≤ π := by
        rw [abs_le]
        constructor <;> linarith only [ht.1.1.1,ht.1.1.2]
      have ht' : t = θ := by
        by_contra hn
        have hlt := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hdist
          (abs_pos.mpr (sub_ne_zero.mpr hn))
        rw [cos_abs,hcos,cos_zero] at hlt
        exact lt_irrefl _ hlt
      exact hne (ht' ▸ ht.1.2)
    have hnon : 0 ≤ face t (ray 1 θ) := ht.2
    rw [h',LinearMap.neg_apply,Tangential.eval,sub_self,cos_zero,mul_one] at hnon
    norm_num at hnon
  have hm : ∃ ε > 0, ∀ t ∈ D, ε ≤ support X t - face t x := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨u,hu',hl⟩ := hd.exists_isMinOn h
      ((support_continuous hX.compact).sub (hc x)).continuousOn
    exact ⟨_,sub_pos.mpr (hstrict _ hu'),fun _ ht => hl ht⟩
  obtain ⟨ε,hε,hm⟩ := hm
  refine ⟨x+ε • ray 1 θ,?_,?_⟩
  · intro φ hφ
    obtain ⟨t,ht,het⟩ := equivalent_angle θ φ
    rw [← face_support_congr het,← het,map_add,map_smul,smul_eq_mul]
    rcases le_total (face t (ray 1 θ)) 0 with hn|hp
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le hn)).trans
        (hX.bound _ _ hx)
    have hb := hm t ⟨⟨ht,subset_closure ⟨φ,hφ,het⟩⟩,hp⟩
    have hv : face t (ray 1 θ) ≤ 1 := by
      rw [Tangential.eval,one_mul]
      exact cos_le_one _
    linarith only [hb,mul_le_mul_of_nonneg_left hv hε.le]
  rw [map_add,map_smul,smul_eq_mul,Tangential.eval,sub_self,cos_zero,mul_one,mul_one,he]
  exact lt_add_of_pos_right _ hε

theorem regular_essential (hX : Figure X) (hθ : RegularNormal X θ)
    (ht : normalOuter T X = X) : θ ∈ closure (saturate T) := by
  by_contra hn
  obtain ⟨x,hx,hh⟩ := regular_margin_direction hX hθ hn
  rw [ht] at hx
  exact hh.not_ge (hX.bound θ _ hx)

end Polygon.CornerRate

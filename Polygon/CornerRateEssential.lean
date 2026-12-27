import Polygon.CornerRateCalibrated

/-! Active directions from a geometric representation of an erosion.
A direction of the minimal normal support cannot be omitted on a
whole neighbourhood. This gives the required approximation as the
erosion scale goes to zero. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {K : Body} {H : Set Plane} {S T : Set ℝ} {A : ℝ → Set ℝ}
  {s r R : ℝ} {c : Plane}

/-- Saturating the angular parameters does not change any half-plane. -/
def saturate (S : Set ℝ) : Set ℝ := {t | ∃ u ∈ S, face t = face u}

theorem saturated (S : Set ℝ) (H : Set Plane) :
    normalOuter (saturate S) H = normalOuter S H := by
  ext x
  constructor
  · exact fun h t ht => h t ⟨t,ht,rfl⟩
  rintro h t ⟨u,hu,he⟩
  rw [support,he]
  exact h u hu

/-- Minimality of the chosen normal support amongst representations
of the body by supporting half-planes. Angles are taken modulo equality
of their normal vectors. -/
def Essential (K : Body) (S : Set ℝ) : Prop :=
  ∀ T : Set ℝ, normalOuter T K.pts = K.pts → S ⊆ closure (saturate T)

/-- A weak consequence of representing the erosion at an intermediate
time with these normals. Only containment in the original body is used. -/
def Retains (K : Body) (H : Set Plane) (s : ℝ) (T : Set ℝ) : Prop :=
  ∀ x : Plane, (∀ t ∈ T, face t x ≤ support K.pts t - s * support H t) → x ∈ K.pts

lemma Retains.of_intermediate {u : ℝ} (hu : u ≤ s) (hc : IsCompact H) (h0 : 0 ∈ H)
    (he : erode K.pts u H =
      {x | ∀ t ∈ T, face t x ≤ support K.pts t - u * support H t}) :
    Retains K H s T := by
  intro x hx
  have h : x ∈ erode K.pts u H := by
    rw [he]
    intro t ht
    exact (hx t ht).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hu (support_nonneg_of_origin hc h0 _)) _)
  simpa using h 0 h0

lemma body_radii (K : Body) :
    ∃ c : Plane, ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      closedBall c r ⊆ K.pts ∧ K.pts ⊆ ball c R := by
  obtain ⟨c,hc⟩ := K.inside
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,hR,hb⟩ := K.compact.isBounded.subset_ball_lt 0 c
  exact ⟨c,r,R,hr,hR,h,hb⟩

lemma support_margin (hr : 0 < r) (h : closedBall c r ⊆ K.pts) (t : ℝ) :
    face t c + r ≤ support K.pts t := by
  have hy : c + ray r t ∈ K.pts := h (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,ray_norm hr.le])
  have hh := (support_max K.compact K.nonempty t).choose_spec.2.2 _ hy
  rwa [map_add,Tangential.eval,sub_self,cos_zero,mul_one] at hh

lemma Retains.covers (h : Retains K H s T) (hc : IsCompact H) (h0 : 0 ∈ H)
    (hr : 0 < r) (hR : 0 < R) (hin : closedBall c r ⊆ K.pts)
    (hout : K.pts ⊆ ball c R) (hs : 0 < s)
    {b : ℝ} (hsub : H ⊆ closedBall 0 b) (hl : s * b ≤ r/2) : Covers (2*R/r) T := by
  intro x hx
  have hx' := norm_pos_iff.mpr hx
  let a := R/‖x‖
  have ha : 0 < a := div_pos hR hx'
  have hnot : c+a • x ∉ K.pts := by
    intro hy
    have hh := hout hy
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
      show a*‖x‖ = R from div_mul_cancel₀ _ hx'.ne'] at hh
    exact lt_irrefl R hh
  have hu := mt (h _) hnot
  push Not at hu
  obtain ⟨t,ht,hh⟩ := hu
  have hb := (mul_le_mul_of_nonneg_left
    ((le_norm_self _).trans (support_le hc ⟨_,h0⟩ t hsub)) hs.le).trans hl
  rw [map_add,map_smul,smul_eq_mul] at hh
  have hl' : r/2 ≤ a * face t x := by linarith only [hh,hb,support_margin hr hin t]
  refine ⟨t,ht,?_⟩
  unfold a at hl'
  field_simp at hl' ⊢
  linarith only [hl']

lemma Covers.mono {C D : ℝ} (h : Covers C T) (hc : 0 < C) (hd : C ≤ D) : Covers D T := by
  intro x hx
  obtain ⟨t,ht,he⟩ := h x hx
  have hp : 0 ≤ face t x := nonneg_of_mul_nonneg_right ((norm_nonneg x).trans he) hc
  exact ⟨t,ht,he.trans (mul_le_mul_of_nonneg_right hd hp)⟩

lemma Essential.omit (he : Essential K S) {θ : ℝ} (hθ : θ ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∉ K.pts, ∀ t, (∀ u, face u = face t → ε ≤ dist u θ) →
      face t x ≤ support K.pts t := by
  let T := {t | ∀ u, face u = face t → ε ≤ dist u θ}
  by_contra h
  have heq : normalOuter T K.pts = K.pts := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hx'
      exact h ⟨x,hx',hx⟩
    exact fun x hx t _ => (support_max K.compact K.nonempty t).choose_spec.2.2 x hx
  obtain ⟨u,⟨t,ht,hu⟩,hlt⟩ := Metric.mem_closure_iff.mp (he T heq hθ) ε hε
  exact (ht u hu).not_gt (by rwa [dist_comm])

lemma Essential.near (he : Essential K S) (hc : IsCompact H) (h0 : 0 ∈ H)
    (ha : ∀ᶠ s in 𝓝[>] (0:ℝ), Retains K H s (A s))
    {θ : ℝ} (hθ : θ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ u ∈ saturate (A s), dist u θ < ε := by
  obtain ⟨x,hx,hh⟩ := he.omit hθ hε
  obtain ⟨c,r,_,hr,_,hin,_⟩ := body_radii K
  let y := fun t : ℝ => (1-t) • x + t • c
  have hy : Continuous y := by unfold y; fun_prop
  have hpre := (hy.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [show y 0 = x by simp [y]] at hpre
  obtain ⟨d,hd,hd',hy'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (hpre.eventually (K.compact.isClosed.isOpen_compl.mem_nhds hx)))).exists
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' := ht.mul_const (boxRadius H)
  rw [zero_mul] at ht'
  filter_upwards [self_mem_nhdsWithin,ha,ht'.eventually (gt_mem_nhds (mul_pos hd hr))]
    with s (hs : 0 < s) hret hsmall
  by_contra h
  apply hy'
  apply hret
  intro t hta
  have hz : face t x ≤ support K.pts t := hh t fun u hu =>
    not_lt.mp fun hl => h ⟨u,⟨t,hta,hu⟩,hl⟩
  have hb := (mul_le_mul_of_nonneg_left
    ((le_norm_self _).trans (support_le hc ⟨_,h0⟩ t (boxRadius_contains hc))) hs.le).trans
      hsmall.le
  unfold y
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [hb,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hd'.le),
    mul_le_mul_of_nonneg_left (support_margin hr hin t) hd.le]

private lemma choose_near {θ : ℝ}
    (h : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ u ∈ A s, dist u θ < ε) :
    ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] 0) (𝓝 θ) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), a s ∈ A s := by
  have hsel (s : ℝ) : ∃ u, 0 < s → (A s).Nonempty →
      u ∈ A s ∧ dist θ u < infDist θ (A s)+s := by
    by_cases hs : 0 < s ∧ (A s).Nonempty
    · obtain ⟨u,hu,hd⟩ := (infDist_lt_iff (x:=θ) hs.2).mp
        (lt_add_of_pos_right _ hs.1)
      exact ⟨u,fun _ _ => ⟨hu,hd⟩⟩
    exact ⟨θ,fun hp he => (hs ⟨hp,he⟩).elim⟩
  choose a ha using hsel
  refine ⟨a,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    have hε' := half_pos hε
    filter_upwards [self_mem_nhdsWithin,h (ε/2) hε',
      (gt_mem_nhds hε').filter_mono nhdsWithin_le_nhds] with s (hs : 0 < s) hu hs'
    obtain ⟨u,hu,hu'⟩ := hu
    have h' := (ha s hs ⟨_,hu⟩).2
    rw [dist_comm] at hu'
    rw [dist_comm]
    exact h'.trans (by linarith only [hs',hu',infDist_le_dist_of_mem (x:=θ) hu])
  filter_upwards [self_mem_nhdsWithin,h 1 zero_lt_one] with s (hs : 0 < s) hu
  obtain ⟨_,hx,_⟩ := hu
  exact (ha s hs ⟨_,hx⟩).1

theorem Essential.approaches (he : Essential K S) (hc : IsCompact H) (h0 : 0 ∈ H)
    (ha : ∀ᶠ s in 𝓝[>] (0:ℝ), Retains K H s (A s)) :
    Approaches (fun s => saturate (A s)) S :=
  fun _ ht => choose_near fun _ hε => he.near hc h0 ha ht hε

end Polygon.CornerRate

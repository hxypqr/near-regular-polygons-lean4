import Polygon.CornerRateStages

/-! The tangential polygon for an arbitrary ordered fan. Each side
remains active in the erosion by a fixed compact path for all
sufficiently small positive scales. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {m : ℕ} {θ δ : Fin m → ℝ} {H : Set Plane} (F : Cyclic θ δ)

def tangentSet (θ : Fin m → ℝ) : Set Plane := {x | ∀ i, face (θ i) x ≤ 1}

lemma tangent_eq (θ : Fin m → ℝ) :
    tangentSet θ = fanOuter θ (closedBall (0:Plane) 1) := by
  simp [tangentSet,fanOuter,unit_support]

lemma tangent_convex (θ : Fin m → ℝ) : Convex ℝ (tangentSet θ) := by
  intro x hx y hy a b ha hb hab i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)

lemma tangent_inside (θ : Fin m → ℝ) : (interior (tangentSet θ)).Nonempty := by
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  change ∀ᶠ x in 𝓝 (0:Plane), ∀ i, face (θ i) x ≤ 1
  rw [eventually_all]
  intro i
  have h := (face (θ i)).continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ ht => ht.le

set_option maxHeartbeats 700000 in
include F in
lemma tangent_compact : IsCompact (tangentSet θ) := by
  let f := fun x : Plane => ∑ i, max (face (θ i) x) 0
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    (face (θ i)).continuous_of_finiteDimensional.max continuous_const
  have hs : (sphere (0:Plane) 1).Nonempty := by
    refine ⟨ray 1 0,?_⟩
    rw [mem_sphere,dist_zero_right]
    have h := frame_norm 0 (ray 1 0)
    simp [tangent,Tangential.eval] at h
    nlinarith [norm_nonneg (ray 1 0)]
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn hs hf.continuousOn
  have hv' : v ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨j,hj⟩ := F.positive hv'
  have hp : 0 < f v := hj.trans_le ((le_max_left _ _).trans
    (Finset.single_le_sum (f:=fun i => max (face (θ i) v) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ j)))
  have hc : IsClosed (tangentSet θ) := by rw [tangent_eq]; exact fanOuter_closed _ _
  apply (isCompact_closedBall (0:Plane) ((m:ℝ)/f v)).of_isClosed_subset hc
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_cases hz : x = 0
  · rw [hz,norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) hp.le
  have hu : ‖x‖⁻¹ • x ∈ sphere (0:Plane) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']
  have he : f (‖x‖⁻¹ • x) = ‖x‖⁻¹ * f x := by
    unfold f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  have hm : f v ≤ f (‖x‖⁻¹ • x) := hmin hu
  rw [he,le_inv_mul_iff₀ (norm_pos_iff.mpr hz)] at hm
  rw [le_div_iff₀ hp]
  exact hm.trans ((Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => max_le (hx i) zero_le_one)).trans_eq (by simp))

def tangentBody (F : Cyclic θ δ) : Body where
  pts := tangentSet θ
  compact := F.tangent_compact
  convex := tangent_convex θ
  inside := tangent_inside θ

lemma tangent_erode (hc : IsCompact H) (hne : H.Nonempty) {s : ℝ} (hs : 0 ≤ s) (x : Plane) :
    x ∈ erode F.tangentBody.pts s (convexHull ℝ H) ↔
      ∀ i, face (θ i) x ≤ 1 - s * support H (θ i) := by
  rw [← hull F.tangentBody.convex]
  constructor
  · intro h i
    obtain ⟨y,hy,he,_⟩ := support_max hc hne (θ i)
    have h' : face (θ i) (x+s • y) ≤ 1 := h y hy i
    rw [map_add,map_smul,smul_eq_mul,he] at h'
    exact le_sub_iff_add_le.mpr h'
  intro h y hy i
  have hh := (support_max hc hne (θ i)).choose_spec.2.2 y hy
  rw [map_add,map_smul,smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hs)).trans
    (le_sub_iff_add_le.mp (h i))

include F in
lemma active_eventually (H : Set Plane) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i j,
      face (θ j) (ray (1 - s * support H (θ i)) (θ i)) ≤ 1 - s * support H (θ j) := by
  simp only [eventually_all]
  intro i j
  by_cases he : j = i
  · subst j; simp [Tangential.eval]
  have hc : cos (θ j - θ i) < 1 := lt_of_le_of_ne (cos_le_one _) (F.separated he)
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ((ht.mul_const (support H (θ i))).const_sub 1).mul_const (cos (θ j - θ i))
  have h₂ := (ht.mul_const (support H (θ j))).const_sub 1
  rw [zero_mul,sub_zero,one_mul] at h₁
  rw [zero_mul,sub_zero] at h₂
  filter_upwards [h₁.eventually_lt h₂ hc] with s hs
  rw [Tangential.eval]
  exact hs.le

lemma active_data (hc : IsCompact H) (h0 : 0 ∈ H) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      let E := erode F.tangentBody.pts s (convexHull ℝ H)
      IsCompact E ∧ E.Nonempty ∧
      (∀ i, support E (θ i) = 1-s*support H (θ i)) ∧ E = fanOuter θ E := by
  filter_upwards [self_mem_nhdsWithin,F.active_eventually H] with s (hs : 0 < s) ha
  let E := erode F.tangentBody.pts s (convexHull ℝ H)
  have e : E = ⋂ i, {x | face (θ i) x ≤ 1-s*support H (θ i)} := by
    ext x
    rw [mem_iInter]
    exact F.tangent_erode hc ⟨_,h0⟩ hs.le x
  have he : IsClosed E := by
    rw [e]
    exact isClosed_iInter fun _ => isClosed_le (face _).continuous_of_finiteDimensional
      continuous_const
  have hs' : E ⊆ F.tangentBody.pts := by
    intro x hx
    simpa using hx 0 (subset_convexHull ℝ _ h0)
  have hi (i : Fin m) : ray (1-s*support H (θ i)) (θ i) ∈ E :=
    (F.tangent_erode hc ⟨_,h0⟩ hs.le _).mpr (ha i)
  have hh (i) : support E (θ i) = 1-s*support H (θ i) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨_,hi i,by simp [Tangential.eval]⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (F.tangent_erode hc ⟨_,h0⟩ hs.le x).mp hx i
  refine ⟨F.tangentBody.compact.of_isClosed_subset he hs',⟨_,hi F.nonempty.some⟩,hh,?_⟩
  change E = fanOuter θ E
  ext x
  change x ∈ E ↔ ∀ i, face (θ i) x ≤ support E (θ i)
  simp_rw [hh]
  exact F.tangent_erode hc ⟨_,h0⟩ hs.le x

end Polygon.CornerRate.Cyclic

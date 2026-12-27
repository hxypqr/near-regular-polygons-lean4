import Polygon.CornerRateCalibrate

/-! Calibration using the classical polygonal heat trace theorem.
Only polygons tangent to the unit circle are needed. In particular
the joint support-moment formula is not an input to this route. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {m n : ℕ} {θ δ : Fin m → ℝ}

/-- The scalar heat-trace remainder after the first two terms. -/
def twoTerms (K : Body) (t : ℝ) :=
  heat K t - area K/(4*π*t) + perimeter K/(8*sqrt (π*t))

/-- The classical heat coefficient, restricted to tangential
polygons. The interior angles are π minus the exterior gaps. -/
def ClassicalPolygon : Prop := ∀ {m : ℕ} {θ δ : Fin m → ℝ} (F : Cyclic θ δ),
  Tendsto (twoTerms F.tangentBody) (𝓝[>] 0)
    (𝓝 (∑ i, (π/(π-δ i) - (π-δ i)/π)/24))

lemma scale_bridge {s : ℝ} (hs : 0 < s) (K : Body) :
    corner K s = (2*π)*twoTerms K (s^2/2) := by
  have h : sqrt (π/8) * sqrt (π*(s^2/2)) = π*s/4 := by
    rw [← sqrt_mul (by positivity),show π / 8 * (π * (s^2 / 2)) = (π*s/4)^2 by ring,
      sqrt_sq (by positivity)]
  rw [corner,scaled,U,twoTerms]
  have hp : 0 < sqrt (π*(s^2/2)) := by positivity
  field_simp
  rw [← mul_div_assoc] at h
  linarith only [congrArg (fun u => u * s * perimeter K) h]

lemma scale_limit {C : ℝ} (h : Tendsto (twoTerms K) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (corner K) (𝓝[>] 0) (𝓝 (2*π*C)) := by
  have ht : Tendsto (fun s : ℝ => s^2/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hlim : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hlim.pow 2).div_const 2
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact show 0 < s^2/2 by positivity
  apply ((h.comp ht).const_mul (2*π)).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (scale_bridge hs K).symm

lemma ClassicalPolygon.identify (h : ClassicalPolygon) (F : Cyclic θ δ)
    (D : Bounds L F.tangentBody) (hc : ∀ ω, IsCompact (L.path ω)) :
    (∫ ω, fanSum θ δ (L.path ω) ∂L.μ) =
      2*π * ∑ i, (Angles.ratio (δ i) - 1/Angles.ratio (δ i))/24 := by
  have he (i) : Angles.ratio (δ i) = π/(π-δ i) := by
    have hd := sub_pos.mpr (F.gap i).2
    rw [Angles.ratio,show 1-δ i/π = (π-δ i)/π by field_simp,inv_div]
  simp_rw [he,one_div,inv_div]
  exact tendsto_nhds_unique (F.corner_limit D hc) (scale_limit (h F))

/-- The equally spaced fan is a particular ordered finite system. -/
def regularOrder (hn : 3 ≤ n) : Cyclic (normal (n:=n)) (fun _ => turn n) := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨inferInstance,Equiv.addRight (1:Fin n),fun _ => turn_mem hn,next_normal hn,?_⟩
  intro i j hij
  have ht := (turn_mem hn).1
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have h' : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have hb := mul_le_mul_of_nonneg_right h ht.le
  have hb' := mul_le_mul_of_nonneg_right h' ht.le
  have hi := show 0 ≤ (i.val:ℝ)*turn n by positivity
  have hj := show 0 ≤ (j.val:ℝ)*turn n by positivity
  have hd := turn_mul hn
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hlt
    refine ⟨normal j-normal i,⟨?_,?_⟩,Or.inl (by ring)⟩
    · unfold normal
      linarith only [mul_le_mul_of_nonneg_right he ht.le]
    · unfold normal
      linarith only [hb',hd,hi]
  have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hgt
  refine ⟨normal j-normal i+2*π,⟨?_,?_⟩,Or.inr (by ring)⟩
  · unfold normal
    linarith only [hb,hd,hj]
  · unfold normal
    linarith only [mul_le_mul_of_nonneg_right he ht.le]

theorem ClassicalPolygon.regular_outer (h : ClassicalPolygon) (hn : 3 ≤ n)
    (D : ∀ P, Bounds L P) (hc : ∀ ω, IsCompact (L.path ω)) :
    (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ) = (2*π/12)*(Angles.target n+1) := by
  simp_rw [fun ω => regular_outer_fan hn (hc ω) ⟨_,L.origin ω⟩]
  rw [h.identify (regularOrder hn) (D _) hc,← regular_corner_value hn]
  simp [cornerValue]
  ring

end Polygon.CornerRate

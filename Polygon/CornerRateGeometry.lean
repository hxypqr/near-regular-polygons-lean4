import Polygon.CornerRateMoment
import Polygon.ErosionLimit

/-! Discharge the isoperimetric ratio and quadratic reference fields
of Erosion.Geometry. The linear path functional in any valid Bounds
record is uniquely determined by its bound on the second remainder. -/

noncomputable section
namespace Polygon.CornerRate
open Set Metric Real MeasureTheory Filter Topology Tangential Erosion

variable {n : ℕ} {K : Body} {Ω : Type} [MeasurableSpace Ω] {L : Law Ω}

theorem regular_area (hn : 3 ≤ n) (hK : Regular n K) :
    area K = (n:ℝ) * apothem n / 2 := by
  rw [regular_area_formula hn hK,areaForm]
  simp_rw [width_base hn]
  simp [base]

theorem regular_ratio (hn : 3 ≤ n) (hK : Regular n K) :
    perimeter K ^ 2 / (4 * area K) = (n:ℝ) * tan (π/n) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hπ : π/n < π/2 := (div_lt_iff₀ hp).mpr (by nlinarith [pi_pos])
  have hd := (geom hn).1
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith)
  have hc := cos_pos_of_mem_Ioo (x:=π/n) ⟨by linarith,hπ⟩
  rw [regular_area hn hK,regular_perimeter hn hK,apothem,tan_eq_sin_div_cos]
  field_simp
  norm_num

def totalSupport (n : ℕ) (H : Set Plane) := ∑ i : Fin n, support H (normal i)

lemma sample_eventually (hn : 3 ≤ n) (hK : Regular n K) {ω : Ω}
    (hc : IsCompact (L.path ω)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), sample K s L.path ω = area K -
      s * totalSupport n (L.path ω) + s^2 * volume.real (outer n (L.path ω)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hshort : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i : Fin n, s*width (support (L.path ω)) i ≤ 1 := by
    rw [eventually_all]
    intro i
    have he := ht.mul_const (width (support (L.path ω)) i)
    rw [zero_mul] at he
    exact (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin,hshort] with s (hs : 0 < s) h
  exact regular_mixed hn hK hc ⟨_,L.origin ω⟩ hs.le h

lemma length_unique (hn : 3 ≤ n) (hK : Regular n K) (D : Bounds L K)
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω)) :
    ∀ᵐ ω ∂L.μ, D.length ω = totalSupport n (L.path ω) := by
  have ht : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall step_pos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually D.bound)
  have hb : ∀ᵐ ω ∂L.μ, ∀ i : ℕ, N ≤ i → ‖D.error (step i) ω‖ ≤ D.envelope ω := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : N ≤ i
    · filter_upwards [hN i hi] with ω hω _
      exact hω
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [hc,hb] with ω hω hw
  let A := volume.real (outer n (L.path ω))
  have hz := step_lim.mul_const (D.envelope ω + ‖A‖)
  rw [zero_mul] at hz
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ => D.length ω - totalSupport n (L.path ω))
    atTop (𝓝 (D.length ω - totalSupport n (L.path ω))) from tendsto_const_nhds)
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop N,ht.eventually (sample_eventually hn hK hω)]
    with i hi he
  have hs := step_pos i
  have heq : D.length ω - totalSupport n (L.path ω) = step i * (D.error (step i) ω - A) := by
    rw [Bounds.error,deviation,he]
    unfold A
    field_simp
    ring
  rw [heq,norm_mul,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hw i hi) le_rfl)) hs.le

lemma actual_quadratic (hn : 3 ≤ n) (hK : Regular n K) (D : Bounds L K)
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω)) :
    ∀ᵐ ω ∂L.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), D.error s ω = volume.real (outer n (L.path ω)) := by
  filter_upwards [hc,length_unique hn hK D hc] with ω hω hw
  filter_upwards [self_mem_nhdsWithin,sample_eventually hn hK hω] with s (hs : 0 < s) he
  rw [Bounds.error,deviation,he,hw]
  field_simp
  ring

theorem regular_quadratic (hn : 3 ≤ n) (hK : Regular n K) (D : Bounds L K)
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω))
    (ho : ∀ᵐ ω ∂L.μ, D.outer ω = volume.real (outer n (L.path ω))) :
    ∀ᵐ ω ∂L.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), D.error s ω = D.outer ω := by
  filter_upwards [actual_quadratic hn hK D hc,ho] with ω he hω
  exact hω.symm ▸ he

/-- For a compact path, matching the expected area already determines
any upper comparison variable with that same expectation. -/
theorem quadratic_of_mean (hn : 3 ≤ n) (hK : Regular n K) (D : Bounds L K)
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω))
    (ho : (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ) = ∫ ω, D.outer ω ∂L.μ)
    (hp : 0 < ∫ ω, D.outer ω ∂L.μ) :
    ∀ᵐ ω ∂L.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), D.error s ω = D.outer ω := by
  let Y := fun ω => volume.real (outer n (L.path ω))
  have hi : Integrable Y L.μ := by
    by_contra h
    have he : (∫ ω, Y ω ∂L.μ) = _ := ho
    rw [integral_undef h] at he
    exact hp.ne he
  have hle : ∀ᵐ ω ∂L.μ, Y ω ≤ D.outer ω := by
    filter_upwards [actual_quadratic hn hK D hc,D.upper] with ω he hu
    by_contra! ht
    obtain ⟨b,hb,hb'⟩ := exists_between ht
    obtain ⟨s,he',hs⟩ := (he.and (hu b hb)).exists
    exact hb'.not_ge (he'.symm.trans_lt hs).le
  have hz : (∫ ω, D.outer ω - Y ω ∂L.μ) = 0 := by
    rw [integral_sub D.outer_int hi]
    exact sub_eq_zero.mpr ho.symm
  have hnn : 0 ≤ᵐ[L.μ] (fun ω => D.outer ω - Y ω) :=
    hle.mono fun _ h => sub_nonneg.mpr h
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnn (D.outer_int.sub hi)).mp hz
  exact regular_quadratic hn hK D hc (heq.mono fun _ h => sub_eq_zero.mp h)

/-- Build the existing unrestricted-domain geometry interface with
only an almost-everywhere identification of the outer comparison
variable on the regular reference. -/
def geometry_of_outer (hn : 3 ≤ n) (hK : Regular n K) (L : Law Ω)
    (normals : ∀ P, NormalData P)
    (bounds : ∀ P, Bounds L P)
    (expected : ∀ P, (∫ ω, (bounds P).outer ω ∂L.μ) = (normals P).B)
    (reference : (normals K).B = (2*π/12)*(Angles.target n+1))
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω))
    (ho : ∀ᵐ ω ∂L.μ, (bounds K).outer ω = volume.real (outer n (L.path ω))) :
    Geometry n K Ω where
  law := L
  normals := normals
  ratio := regular_ratio hn hK
  bounds := bounds
  expected := expected
  reference := reference
  quadratic := regular_quadratic hn hK (bounds K) hc ho

/-- Alternatively, one scalar matching expectation suffices. -/
def geometry_of_mean (hn : 3 ≤ n) (hK : Regular n K) (L : Law Ω)
    (normals : ∀ P, NormalData P)
    (bounds : ∀ P, Bounds L P)
    (expected : ∀ P, (∫ ω, (bounds P).outer ω ∂L.μ) = (normals P).B)
    (reference : (normals K).B = (2*π/12)*(Angles.target n+1))
    (hc : ∀ᵐ ω ∂L.μ, IsCompact (L.path ω))
    (ho : (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ) = (normals K).B) :
    Geometry n K Ω where
  law := L
  normals := normals
  ratio := regular_ratio hn hK
  bounds := bounds
  expected := expected
  reference := reference
  quadratic := quadratic_of_mean hn hK (bounds K) hc (ho.trans (expected K).symm) (by
    rw [expected,reference]
    have h := zero_lt_one.trans (Angles.target_gt_one hn)
    positivity)

end Polygon.CornerRate

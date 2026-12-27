import Polygon.CapacityBoundaryGlue
import Polygon.CapacityLipRealization
import Polygon.StrictGreen

/-! A smooth test vanishing on the frontier is admissible in the
weak equation. Its zero extension belongs to the Dirichlet space.
Test against a dense family to identify its energy pairing. -/

noncomputable section
namespace Polygon.Strict.Helm
open MeasureTheory Metric Set Filter Topology Capacity.Dirichlet
open scoped ContDiff NNReal

variable {K : Body} {z : Pair} {Λ : ℝ} {u : Plane → ℝ}

lemma restrict_trial (hu : Trials.Smooth u) (hb : ∀ p ∈ frontier K.pts, u p = 0) :
    ∃ w : Pair, w ∈ H0 K ∧ ∀ᵐ y ∂volume, y ∈ K.pts → w.1 y = u y := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hu.cp hu.cd (by simp)
  obtain ⟨v,hv,hv',hv''⟩ := Capacity.Side.glue_on (K:=K) hL.lipschitzOnWith
    (show LipschitzWith 0 (fun _ : Plane => (0:ℝ)) from LipschitzWith.of_dist_le_mul fun _ _ => by simp).lipschitzOnWith (fun _ hp => hb _ hp)
  obtain ⟨w,hw⟩ := realize_lip (A:=K) hv (fun _ hp => hv'' hp)
  exact ⟨realize K w,pair_mem _,hw.mono fun _ h p => h.trans (hv' p)⟩

lemma D_subset (i : Fin 2) (u : Plane → ℝ) : tsupport (D i u) ⊆ tsupport u :=
  (tsupport_comp_subset (g:=fun L : Plane →L[ℝ] ℝ => L (axis i)) rfl _).trans
    (tsupport_fderiv_subset ℝ)

lemma lap_vanish {v : Plane → ℝ} (hs : tsupport v ⊆ interior K.pts)
    {p : Plane} (hp : p ∉ K.pts) : lap v p = 0 := by
  have he (i : Fin 2) : D i (D i v) p = 0 := by
    have hi : p ∉ tsupport (D i v) := fun h => hp (interior_subset (hs (D_subset i v h)))
    rw [D,fderiv_of_notMem_tsupport ℝ hi]
    rfl
  rw [lap,Pi.add_apply,he,he,add_zero]

lemma inner_smooth (w : Pair) (hu : Trials.Smooth u) :
    inner ℝ w.1 (pair hu).1 = ∫ y, w.1 y * u y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalar_mem hu).coeFn_toLp] with y hy
  change inner ℝ (w.1 y) ((scalar_mem hu).toLp _ y) = _
  rw [hy,Real.inner_apply,mul_comm]

lemma restrict_pairing (hz : z ∈ H0 K) (hu : Trials.Smooth u) {w : Pair}
    (hw : w ∈ H0 K) (he : ∀ᵐ y ∂volume, y ∈ K.pts → w.1 y = u y) :
    inner ℝ z.2 w.2 = inner ℝ z.2 (pair hu).2 := by
  have hc : IsClosed {v : Pair | inner ℝ v.2 w.2 = inner ℝ v.2 (pair hu).2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s:=(tests K : Set Pair)) ?_ hc hz
  rintro _ ⟨v,hv,hs,rfl⟩
  change inner ℝ (pair hv).2 w.2 = inner ℝ (pair hv).2 (pair hu).2
  rw [real_inner_comm,green hw hv,real_inner_comm (pair hu).2,green_smooth hu hv,
    inner_smooth,mass_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hp : y ∈ K.pts
  · rw [hy hp]
  rw [lap_vanish hs hp,mul_zero,mul_zero]

lemma boundary_test (hz : z ∈ H0 K) (hw : Weak K z Λ)
    (hu : Trials.Smooth u) (hb : ∀ p ∈ frontier K.pts, u p = 0) :
    (∫ y, z.1 y * lap u y) = -Λ * ∫ y, z.1 y * u y := by
  obtain ⟨w,hm,he⟩ := restrict_trial hu hb
  have hi : inner ℝ z.1 w.1 = ∫ y, z.1 y * u y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,vanish hz] with y hy hy'
    rw [Real.inner_apply]
    by_cases hp : y ∈ K.pts
    · rw [hy hp]
    rw [hy' (fun h => hp (interior_subset h)),zero_mul,zero_mul]
  have hp := hw w hm
  rw [restrict_pairing hz hu hm he,green hz hu,inner_smooth,hi] at hp
  rw [neg_mul,← hp,neg_neg]

end Polygon.Strict.Helm

import Polygon.OrbitFactorPolynomial
import Polygon.OrbitMetricStability

/-! # Homogeneous Taylor coefficients in centered coordinates

Recover each diagonal Taylor coefficient by dilation. No choice of
symmetric multilinear representatives is required.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset OrbitMetric

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem diag_unique {P Q : FormalMultilinearSeries ℝ V ℝ}
    {f g : V → ℝ} (hP : HasFPowerSeriesAt f P 0) (hQ : HasFPowerSeriesAt g Q 0)
    (h : f =ᶠ[𝓝 0] g) (k : ℕ) (x : V) :
    P k (fun _ => x) = Q k (fun _ => x) := by
  have hz := (hP.congr h).sub hQ
  rw [sub_self] at hz
  exact sub_eq_zero.mp (hz.apply_eq_zero k x)

theorem diag_homogeneous {P : FormalMultilinearSeries ℝ V ℝ} {f : V → ℝ} {d : ℕ}
    (hP : HasFPowerSeriesAt f P 0) (hf : ∀ (r : ℝ) x, f (r • x) = r^d * f x)
    (k : ℕ) (x : V) : P k (fun _ => x) = if k = d then f x else 0 := by
  have hz (m : ℕ) (hm : m ≠ d) (y : V) : P m (fun _ => y) = 0 := by
    let L := (2:ℝ) • ContinuousLinearMap.id ℝ V
    have hL : HasFPowerSeriesAt f P (L 0) := by rw [map_zero]; exact hP
    have ha := diag_unique (hL.compContinuousLinearMap (u:=L) (x:=0))
      (hP.const_smul (c:=(2:ℝ)^d)) (Eventually.of_forall (hf 2)) m y
    change P m (fun _ => (2:ℝ) • y) = (2:ℝ)^d * P m (fun _ => y) at ha
    rw [(P m).map_smul_univ (fun _ => (2:ℝ)) (fun _ => y),
      prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at ha
    exact (mul_eq_zero.mp (show ((2:ℝ)^m - (2:ℝ)^d) * P m (fun _ => y) = 0 by
      rw [sub_mul,ha,sub_self])).resolve_left
      (fun he => hm ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective (sub_eq_zero.mp he)))
  split
  · rename_i h
    subst k
    have hlim : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
      have h := (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hs⟩ := (hpos.and
      (hlim.eventually hP.eventually_hasSum)).exists
    rw [zero_add,hf] at hs
    have ht := hs.unique (hasSum_single d (fun m hm => hz m hm (r • x)))
    rw [(P d).map_smul_univ (fun _ => r) (fun _ => x),
      prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
    exact mul_left_cancel₀ (pow_ne_zero _ hr.ne') ht.symm
  · exact hz k ‹_› x

variable {ι : Type} [Fintype ι]

theorem analytic_poly [FiniteDimensional ℝ V] {f : V → ℝ} (h : f ∈ polys V) :
    AnalyticAt ℝ f 0 := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨L,rfl⟩ := h
    exact L.toContinuousLinearMap.analyticAt 0
  | algebraMap _ => exact analyticAt_const
  | add _ _ _ _ hi hj => exact hi.add hj
  | mul _ _ _ _ hi hj => exact hi.mul hj

theorem coords_expansion [FiniteDimensional ℝ V] {p : ι → V → ℝ} {n : ℕ}
    (hp : ∀ i, p i ∈ polys V) (hd : Degrees p n) :
    ∃ (P : FormalMultilinearSeries ℝ V (ι → ℝ)) (d : ι → ℕ),
      HasFPowerSeriesAt (coords p) P 0 ∧ (∀ i, d i ≤ n) ∧
      ∀ k x i, P k (fun _ => x) i = if k = d i then coords p x i else 0 := by
  choose d hdn hd' using hd
  have hf (i : ι) : ∃ Q : FormalMultilinearSeries ℝ V ℝ,
      HasFPowerSeriesAt (fun x => coords p x i) Q 0 :=
    (analytic_poly (hp i)).sub analyticAt_const
  choose Q hQ using hf
  refine ⟨FormalMultilinearSeries.pi Q,d,HasFPowerSeriesAt.pi hQ,hdn,?_⟩
  intro k x i
  refine diag_homogeneous (d:=d i) (hQ i) ?_ k x
  intro r z
  have h₀ := hd' i r 0
  rw [smul_zero] at h₀
  unfold coords
  rw [hd' i r z,mul_sub,← h₀]

end OrbitFactor
end Polygon

import Polygon.OrbitSpatialWaveTubeTail

/-! # Uniform symbol estimates for the pass band in moving variables -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


variable {r R : ℝ} {C : Cutoff}

lemma radial_bump_smooth (hc : Away C) :
    ContDiff ℝ ∞ (fun p : Plane => (C.chi 3 ‖p‖ : ℂ)) := by
  have ht := Complex.ofRealCLM.contDiff.comp (smooth_chi hc)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · obtain ⟨δ,hδ,ha⟩ := hc
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (eventually_lt_nhds (show ‖p‖ < δ by simpa [hp]))] with y hy
    have hz : C.band.weight ‖y‖ = 0 := by
      by_contra hn
      exact hy.not_ge (ha _ hn)
    simp [Cutoff.chi,hz]
  exact ht.contDiffAt.comp p (contDiffAt_norm ℝ hp)

def radialBump (hc : Away C) : 𝓢(Plane,ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f:=fun p : Plane => (C.chi 3 ‖p‖ : ℂ))
    (by
      obtain ⟨M,hM⟩ := C.band.compact.isCompact.exists_bound_of_continuousOn
        (f:=fun t : ℝ => t) continuous_id.continuousOn
      refine HasCompactSupport.intro (isCompact_closedBall (0:Plane) M) fun p hp => ?_
      rw [mem_closedBall,dist_zero_right] at hp
      have hh : ‖p‖ ∉ tsupport C.band.weight := by
        intro h
        exact hp (by simpa using hM _ h)
      simp [Cutoff.chi,image_eq_zero_of_notMem_tsupport hh])
    (radial_bump_smooth hc)

def Frame.radialFilter (a : Frame r R) (hc : Away C) (η : Plane) :=
  radialBump hc (a.ξ+a.s • η)

lemma Frame.filter_smooth (a : Frame r R) (hc : Away C) :
    ContDiff ℝ ∞ (a.radialFilter hc) :=
  (radialBump hc).smooth'.comp (by fun_prop : ContDiff ℝ ∞ (fun η : Plane => a.ξ+a.s • η))

lemma radial_filter_bound (hr : 0 < r) (R : ℝ) (hc : Away C) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Frame r R, ∀ η : Plane,
      ‖iteratedFDeriv ℝ k (a.radialFilter hc) η‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := jets (radialBump hc) 0 k
  refine ⟨(r/4)^k*M,by positivity,fun a η => ?_⟩
  unfold Frame.radialFilter
  rw [Annulus.norm_rescale a.small.1]
  exact mul_le_mul (pow_le_pow_left₀ a.small.1.le a.small.2.le k)
    (by simpa using hm (a.ξ+a.s • η)) (norm_nonneg _) (by positivity)


open FourierTransform


lemma filtered_cut_bound (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ))
    (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Frame r R, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k
        (fun y => a.radialFilter hc y * a.cut hr g y) η‖ ≤ M := by
  choose A hA ha using radial_filter_bound hr R hc
  choose B hB hb using cut_bound hr R g l
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (k-j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _)
  refine ⟨M,hM,fun a η => ?_⟩
  have he := norm_iteratedFDeriv_mul_le (a.filter_smooth hc)
    ((a.cut hr g).smooth ⊤) η (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg η) l)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  have := hA j
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j a η) (by positivity))
    (hb (k-j) a η) (by positivity) (by positivity)

def Frame.filteredCut (a : Frame r R) (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) :
    𝓢(Plane,ℂ) where
  toFun y := a.radialFilter hc y * a.cut hr g y
  smooth' := (a.filter_smooth hc).mul ((a.cut hr g).smooth ⊤)
  decay' l k := by
    obtain ⟨M,_,h⟩ := filtered_cut_bound hr R hc g l k
    exact ⟨M,h a⟩

def Frame.filtered (a : Frame r R) (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) :
    𝓢(Plane,ℂ) := 𝓕⁻ (a.filteredCut hr hc (𝓕 g))

theorem filtered_bounded (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ)) :
    Bornology.IsVonNBounded ℂ (Set.range (fun a : Frame r R => a.filtered hr hc g)) := by
  have h : Bornology.IsVonNBounded ℂ
      (Set.range (fun a : Frame r R => a.filteredCut hr hc (𝓕 g))) := by
    apply (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mpr
    rintro ⟨l,k⟩
    obtain ⟨M,hM,hm⟩ := filtered_cut_bound hr R hc (𝓕 g) l k
    refine ⟨M+1,by positivity,?_⟩
    rintro _ ⟨a,rfl⟩
    exact lt_of_le_of_lt
      (SchwartzMap.seminorm_le_bound ℂ l k (a.filteredCut hr hc (𝓕 g)) hM (hm a))
      (lt_add_one _)
  have hh := h.image (fourierInvCLM ℂ 𝓢(Plane, ℂ))
  rw [← Set.range_comp] at hh
  exact hh

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving


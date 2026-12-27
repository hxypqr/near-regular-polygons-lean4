import Polygon.OrbitSpatialFamilyFilterMap

/-! # Uniform filtered packet bounds over arbitrary bounded families

The Fourier transform carries the incoming family into a bounded set. Each
Schwartz seminorm of the moving symbol product uses finitely many seminorms
of the transformed family, uniformly over all admissible frames.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray FourierTransform
open scoped ContDiff SchwartzMap

variable {r R : ℝ} {C : Cutoff}

variable {S : Set 𝓢(Plane,ℂ)}

lemma jets_family (hS : Bornology.IsVonNBounded ℂ S) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ η : Plane,
      (1+‖η‖)^l * ‖iteratedFDeriv ℝ k g η‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_finset_seminorm_bounded.mp
    hS (Finset.Iic (l,k))
  refine ⟨2^l*M,by positivity,fun g hg η => ?_⟩
  exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(l,k)) (k:=l) (n:=k)
    le_rfl le_rfl g η).trans (mul_le_mul_of_nonneg_left (hm g hg).le (by positivity))

lemma cut_bound_family (hr : 0 < r) (R : ℝ) (hS : Bornology.IsVonNBounded ℂ S) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ a : Frame r R, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k (fun y => symbol hr a.ξ a.s a.t y * g y) η‖ ≤ M := by
  choose A hA ha using symbol_bound hr R
  choose B hB hb using jets_family hS
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (l+j) (k-j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _ _)
  refine ⟨M,hM,fun g hg a η => ?_⟩
  have he := norm_iteratedFDeriv_mul_le (symbol_smooth hr a.small.1 a.band.1 a.t)
    (g.smooth ⊤) η (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg η) l)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg η)
    (le_add_of_nonneg_left zero_le_one) l)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ha j a.ξ a.band a.t a.time a.s a.small η) (by positivity)) (norm_nonneg _))
    (by positivity) (by positivity)).trans ?_
  have hx := hb (l+j) (k-j) g hg η
  rw [pow_add] at hx
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (Nat.cast_nonneg (k.choose j)) (hA j)))

lemma filtered_cut_bound_family (hr : 0 < r) (R : ℝ) (hc : Away C) (hS : Bornology.IsVonNBounded ℂ S)
    (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ a : Frame r R, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k
        (fun y => a.radialFilter hc y * a.cut hr g y) η‖ ≤ M := by
  choose A hA ha using radial_filter_bound hr R hc
  choose B hB hb using cut_bound_family hr R hS l
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (k-j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _)
  refine ⟨M,hM,fun g hg a η => ?_⟩
  have he := norm_iteratedFDeriv_mul_le (a.filter_smooth hc)
    ((a.cut hr g).smooth ⊤) η (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg η) l)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  have := hA j
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j a η) (by positivity))
    (hb (k-j) g hg a η) (by positivity) (by positivity)

theorem filtered_bounded_family (hr : 0 < r) (R : ℝ) (hc : Away C)
    (hS : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ
      {f | ∃ (a : Frame r R) (g : 𝓢(Plane,ℂ)), g ∈ S ∧ a.filtered hr hc g = f} := by
  have h : Bornology.IsVonNBounded ℂ
      {f | ∃ (a : Frame r R) (g : 𝓢(Plane,ℂ)), g ∈ S ∧ a.filteredCut hr hc (𝓕 g) = f} := by
    apply (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mpr
    rintro ⟨l,k⟩
    obtain ⟨M,hM,hm⟩ := filtered_cut_bound_family hr R hc
      (hS.image (fourierCLM ℂ 𝓢(Plane,ℂ))) l k
    refine ⟨M+1,by positivity,?_⟩
    rintro _ ⟨a,g,hg,rfl⟩
    exact lt_of_le_of_lt
      (SchwartzMap.seminorm_le_bound ℂ l k (a.filteredCut hr hc (𝓕 g)) hM
        (hm (𝓕 g) ⟨g,hg,rfl⟩ a)) (lt_add_one _)
  apply (h.image (fourierInvCLM ℂ 𝓢(Plane,ℂ))).subset
  rintro _ ⟨a,g,hg,rfl⟩
  exact ⟨_,⟨a,g,hg,rfl⟩,rfl⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

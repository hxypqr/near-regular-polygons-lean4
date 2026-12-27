import Polygon.OrbitHexWaveSommerfeldAnnulusMany
import Polygon.OrbitHexWaveMaskFamily

/-! Smooth angular masks realized on the physical plane. Directions may
collide. The derivative constants only depend on the cardinality bound. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral OrbitMark OrbitFactor
open scoped ContDiff
variable {n J : ℕ} [NeZero n] {a b : ℝ} {S : Finset ℝ}

def jetCost (J k : ℕ) := (2^k * Strict.cap_jets.choose k)^J

def angleMask (S : Finset ℝ) (a : ℝ) : ℝ → ℝ :=
  if ha : 0 < a then (Strict.combine_windows ha (Strict.cap_jets.choose_spec _ ha) S).choose else fun _ => 0

lemma angleMask_uniform (hS : S.card ≤ J) (ha : 0 < a) :
    Strict.Uniform a (jetCost J) (angleMask S a) := by
  rw [angleMask,dif_pos ha]
  have h := (Strict.combine_windows ha (Strict.cap_jets.choose_spec _ ha) S).choose_spec.1
  have hle (k) : 1 ≤ 2^k * Strict.cap_jets.choose k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      ((Strict.cap_jets.choose_spec a ha 0).large _)
  refine ⟨h.smooth,h.small,fun k => one_le_pow₀ (hle k),?_⟩
  intro k j hj t
  exact (h.jets k j hj t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hle k) hS) (by positivity))

lemma angleMask_smooth (S : Finset ℝ) (a : ℝ) : ContDiff ℝ ∞ (angleMask S a) := by
  by_cases ha : 0 < a
  · exact (angleMask_uniform (le_refl S.card) ha).smooth
  rw [angleMask,dif_neg ha]
  exact contDiff_const

lemma angleMask_range (S : Finset ℝ) (a t : ℝ) : angleMask S a t ∈ Icc (0:ℝ) 1 := by
  by_cases ha : 0 < a
  · exact (angleMask_uniform (le_refl S.card) ha).small t
  simp [angleMask,ha]

lemma angleMask_one (ha : 0 < a) {t : ℝ} (hb : b ∈ S) (ht : |t-b| ≤ a) :
    angleMask S a t = 1 := by
  rw [angleMask,dif_pos ha]
  exact (Strict.combine_windows ha (Strict.cap_jets.choose_spec _ ha) S).choose_spec.2.2.2.1 b hb t (by rwa [Real.dist_eq])

lemma angleMask_zero {t : ℝ} (ht : ∀ b ∈ S, 2*a ≤ |t-b|) :
    angleMask S a t = 0 := by
  by_cases ha : 0 < a
  · rw [angleMask,dif_pos ha]
    exact (Strict.combine_windows ha (Strict.cap_jets.choose_spec _ ha) S).choose_spec.2.2.2.2 t
      (fun c hc => by rw [Real.dist_eq];exact ht c hc)
  simp [angleMask,ha]

def directionMask (z : space n) (i : Fin n) (S : Finset ℝ) (a : ℝ) : FilterMask where
  f y := (angleMask S a (Sector.azimuth (centerFrame z i y)) : ℂ)
  measurable := (Complex.continuous_ofReal.measurable.comp
    ((angleMask_smooth S a).continuous.measurable.comp
      (Sector.azimuth_meas.comp (center_preserving z i).measurable))).aestronglyMeasurable
  bounded := by
    filter_upwards with y
    rw [Complex.norm_real,Real.norm_of_nonneg (angleMask_range S a _).1]
    exact (angleMask_range S a _).2

lemma directionMask_slices (z : space n) (i : Fin n) (a : ℝ) (hS : S.card ≤ J) :
    Slices (directionMask z i S a) (centerFrame z i) (2*a) J := by
  refine ⟨⟨Complex.continuous_ofReal.measurable.comp
    ((angleMask_smooth S a).continuous.measurable.comp
      (Sector.azimuth_meas.comp (center_preserving z i).measurable)),?_⟩,S,hS,?_⟩
  · intro y
    simp only [directionMask,Complex.norm_real,Real.norm_of_nonneg (angleMask_range S a _).1]
    exact (angleMask_range S a _).2
  intro y hy
  by_contra h
  push Not at h
  apply hy
  dsimp [directionMask]
  rw [angleMask_zero,Complex.ofReal_zero]
  intro c hc
  by_contra! he
  apply h c hc
  exact ⟨by linarith [(abs_lt.mp he).1],by linarith [(abs_lt.mp he).2]⟩

end Polygon.Transfer.NormalForm.Sectors.Annulus


import Polygon.OrbitWordStationary

/-! # Radial critical equations of the cyclic phase -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset

def radiusAt (s z : ℝ) := √(s^2 + z^2)

lemma radius_axis {s : ℝ} (hs : 0 < s) : radiusAt s 0 = s := by
  simp only [radiusAt,zero_pow (show (2:ℕ) ≠ 0 by decide),add_zero,sqrt_sq hs.le]

lemma radius_diff {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (radiusAt s) (z / radiusAt s z) z := by
  have h := (((hasDerivAt_id' z).pow 2).const_add (s^2)).sqrt
    (by positivity : s^2 + z^2 ≠ 0)
  convert h using 1 <;> first | rfl | (unfold radiusAt; norm_num; ring)

def legPhase (ℓ s ρ z : ℝ) := ρ * (radiusAt s z + radiusAt (ℓ-s) z)

theorem legPhase_stationary {ℓ s : ℝ} (ρ : ℝ) (hs : 0 < s) (he : s < ℓ) :
    HasDerivAt (legPhase ℓ s ρ) 0 0 ∧
      HasDerivAt (deriv (legPhase ℓ s ρ)) (transverse ℓ s ρ) 0 := by
  have h (z : ℝ) := ((radius_diff hs z).add (radius_diff (sub_pos.mpr he) z)).const_mul ρ
  have hg : deriv (legPhase ℓ s ρ) =
      fun z => ρ * (z / radiusAt s z + z / radiusAt (ℓ-s) z) :=
    funext fun z => (h z).deriv
  constructor
  · have h₀ := h 0
    simp only [zero_div,zero_add,mul_zero] at h₀
    exact h₀
  rw [hg]
  have h₁ (a : ℝ) (ha : 0 < a) : HasDerivAt (fun z => z / radiusAt a z) (1/a) 0 := by
    have hm := (hasDerivAt_id' (0:ℝ)).div (radius_diff ha 0)
      (by rw [radius_axis ha]; exact ha.ne')
    rw [radius_axis ha] at hm
    convert hm using 1 <;> first | rfl | (field_simp;ring)
  have hp := sub_pos.mpr he
  convert ((h₁ _ hs).add (h₁ _ hp)).const_mul ρ using 1 <;>
    first | rfl | (unfold transverse; field_simp; ring)

variable {n r : ℕ} [NeZero n] [NeZero r]

def cyclicPhase (ℓ T s z f : Fin r → ℝ) :=
  ∑ j, f j * (radiusAt (ℓ (j-1) - s (j-1)) (z (j-1)) + radiusAt (s j) (z j) - T j)

theorem cyclic_axis {ℓ T s : Fin r → ℝ} (ρ : ℝ)
    (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (ℓ i)) :
    cyclicPhase ℓ T s 0 (fun _ => ρ) = ρ * ((∑ j, ℓ j) - ∑ j, T j) := by
  have he : (∑ j, (ℓ (j-1) - s (j-1))) = ∑ j, (ℓ j - s j) :=
    Equiv.sum_comp (Equiv.subRight (1:Fin r)) (fun j => ℓ j - s j)
  unfold cyclicPhase
  simp_rw [Pi.zero_apply,fun i => radius_axis (hs i).1,
    fun i => radius_axis (sub_pos.mpr (hs i).2)]
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,he,sum_sub_distrib,sub_add_cancel]

theorem Circuit.phase_on_axis (hn : 3 ≤ n) (C : Circuit n r) {s T : Fin r → ℝ} (hs : C.Cuts s)
    {L : ℝ} (hT : ∑ j, T j = L) (ρ : ℝ) :
    ∀ᶠ x in 𝓝 (0:OrbitMark.space n),
      cyclicPhase (fun i => (C.legs i).length x) T s 0 (fun _ => ρ) =
        ρ * (totalLength C.legs x - L) := by
  have hn' : 3 ≤ n → ∀ᶠ x in 𝓝 (0:OrbitMark.space n),
      ∀ i, s i ∈ Set.Ioo (0:ℝ) ((C.legs i).length x) := by
    intro hn
    apply eventually_all.mpr
    intro i
    filter_upwards [((C.legs i).smooth hn).continuousAt.eventually
      (lt_mem_nhds (hs i).2)] with x hx
    exact ⟨(hs i).1,hx⟩
  filter_upwards [hn' hn] with x hx
  rw [cyclic_axis ρ hx,hT,totalLength]

end Transfer
end Polygon

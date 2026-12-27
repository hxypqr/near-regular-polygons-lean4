import Polygon.CapacityHelmLocal
import Polygon.CapacityHelmRadius
import Polygon.CapacityHelmDecay

/-! Uniform global Lipschitz representatives of arbitrary weak Dirichlet
eigenmodes. The bound depends only on the eigenvalue and mass bounds. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped NNReal

theorem uniform (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ∃ J : ℝ≥0, ∀ {U : Set Plane} {f : Plane → ℝ} {Λ : ℝ},
      IsOpen U → Integrable f volume → Equation U f Λ →
      |Λ| ≤ L → (∀ᵐ p ∂volume, Decay U D f p) →
      ∃ g : Plane → ℝ, LipschitzWith J g ∧ f =ᵐ[volume] g := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport smooth_φ.cp smooth_φ.cd (by simp)
  obtain ⟨E,hE⟩ := ContDiff.lipschitzWith_of_hasCompactSupport smooth_ψ.cp smooth_ψ.cd (by simp)
  have hs := size_pos zero_lt_one
  have hm := mass_pos
  let A := 2*size 1*(4*D)*C + L*size 1*(4*D)*E
  have ha : 0 ≤ A := by unfold A; positivity
  let J : ℝ≥0 := ⟨max (9*D) (A/mass),by positivity⟩
  refine ⟨J,?_⟩
  intro U f Λ ho hf he hl hd
  let S := {p | Decay U D f p ∧ Tendsto (avg f p) (𝓝[>] 0) (𝓝 (mass*f p))}
  have hS : LipschitzOnWith J f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases radius ho hD hd hx.1 hy.1 with h|⟨R,hR,hR',hu,hb⟩
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (9*D) (A/mass)) dist_nonneg)
    rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm _ mass]
    have hh := local_bound hf he hR (by positivity) hu hb hC hE hx.2 hy.2
    refine hh.trans ?_
    calc
      _ = 2*size 1*(4*D)*C*dist x y + |Λ| *size 1*(4*D)*E*dist x y*R^2 := by
        field_simp
      _ ≤ 2*size 1*(4*D)*C*dist x y + L*size 1*(4*D)*E*dist x y*1 := by
        have hsq : R^2 ≤ 1 := by nlinarith
        gcongr
      _ = _ := by unfold A; ring
  obtain ⟨g,hg,hg'⟩ := hS.extend_real
  exact ⟨g,hg,(hd.and (avg_limit hf)).mono fun _ hp => hg' hp⟩

end Polygon.Strict.Helm

namespace Polygon.Strict
open Real MeasureTheory Filter Topology Metric Set
open scoped NNReal

lemma weak_integrable {K : Body} {z : Pair} (hz : z ∈ H0 K) : Integrable (⇑z.1) volume := by
  have hi := integrableOn_Lp_of_measure_ne_top z.1 (by norm_num) K.compact.measure_lt_top.ne
  apply ((integrable_indicator_iff K.compact.measurableSet).mpr hi).congr
  filter_upwards [vanish hz] with y hy
  by_cases hk : y ∈ K.pts
  · exact indicator_of_mem hk _
  rw [indicator_of_notMem hk,hy (fun h => hk (interior_subset h))]

theorem weak_lipschitz (L N : ℝ) :
    ∃ J : ℝ≥0, ∀ {K : Body} {z : Pair} {Λ : ℝ},
      z ∈ H0 K → Weak K z Λ → |Λ| ≤ L → ‖z.1‖ ≤ N →
      ∃ g : Plane → ℝ, LipschitzWith J g ∧ ⇑z.1 =ᵐ[volume] g := by
  obtain ⟨J,hJ⟩ := Helm.uniform |L| (exp (L/2)*|N|) (abs_nonneg _) (by positivity)
  refine ⟨J,?_⟩
  intro K z Λ hz hw hl hn
  apply hJ isOpen_interior (weak_integrable hz) (Helm.equation_of_weak hz hw)
    (hl.trans (le_abs_self _))
  have ht : exp (Λ/2)*‖z.1‖ ≤ exp (L/2)*|N| := by
    have hl' := (le_abs_self _).trans hl
    have hn' := hn.trans (le_abs_self _)
    gcongr
  filter_upwards [weak_decay hz hw] with p hp
  exact ⟨hp.1.trans ht,fun q hq =>
    (hp.2 q hq).trans (mul_le_mul_of_nonneg_right ht dist_nonneg)⟩

end Polygon.Strict

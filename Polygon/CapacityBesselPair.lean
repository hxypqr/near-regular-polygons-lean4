import Polygon.CapacityBesselClassical
import Polygon.CapacityBesselPatch

/-! A direct construction of the two reference-arc traces in the
patch and vertex hypotheses from planar eigenfunctions. -/

noncomputable section
namespace Polygon.Capacity.Bessel
open Real Strict Set Topology Filter Dirichlet
open scoped NNReal

lemma ray_unit (a : ℝ) : ‖ray a‖ = 1 := by
  have h : ‖ray a‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp [ray,axis]
  nlinarith [norm_nonneg (ray a)]

lemma ray_turn (a : ℝ) : Side.turn (ray a) = tangent a := by
  ext i
  fin_cases i <;> simp [Side.turn,ray,tangent,axis]

namespace Chart

variable {S : Chart} {f g : Plane → ℝ} {δ Λ r θ : ℝ} {L : ℝ≥0}

def outer (S : Chart) (f : Plane → ℝ) (t : ℝ) := f (S.point 1 t) / S.ρ^S.ν

structure Ground (S : Chart) (f : Plane → ℝ) (δ : ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzOnWith L (S.outer f) (Icc 0 π)
  nonneg : ∀ t ∈ Icc 0 π, 0 ≤ f (S.point 1 t)
  mid : δ ≤ S.outer f (π/2)

lemma Classical.positive (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ * S.ρ^2 ≤ 1)
    (hg : S.Ground f δ L) : Arc.PositiveArc (h.sector h₀ h₁).trace δ L := by
  constructor
  · intro a ha b hb
    rw [h.trace h₀ h₁ _ ha,h.trace h₀ h₁ _ hb]
    exact hg.lip ha hb
  · intro a ha
    rw [h.trace h₀ h₁ _ ha]
    exact div_nonneg (hg.nonneg _ ha) (rpow_pos_of_pos S.radius_pos _).le
  · rw [h.trace h₀ h₁ _ (left_mem_Icc.mpr pi_pos.le),h.left _ (right_mem_Icc.mpr zero_le_one),zero_div]
  · rw [h.trace h₀ h₁ _ ⟨(half_pos pi_pos).le,by linarith [pi_pos]⟩]
    exact hg.mid

structure Pair (S : Chart) (f g : Plane → ℝ) (δ : ℝ) (L : ℝ≥0) (Λ Γ : ℝ) : Prop where
  mode : S.Classical f Λ
  ground : S.Classical g Γ
  mode_nonneg : 0 ≤ Λ
  ground_nonneg : 0 ≤ Γ
  mode_size : Λ * S.ρ^2 ≤ 1
  ground_size : Γ * S.ρ^2 ≤ 1
  upper : ∀ t ∈ Icc 0 π, |S.outer f t| ≤ L*π
  positive : S.Ground g δ L

variable {Γ : ℝ}

theorem Pair.patch (h : S.Pair f g δ L Λ Γ)
    (hr : r ∈ Ioo 0 (S.ρ/2)) (ht : θ ∈ Ioo 0 (π/S.ν))
    (hm : Expansion.modulus S.ρ (3*(L*π)) * r ≤ firstBound δ L / 2) :
    BesselPatch f g (S.vertex + r • ray (S.β + θ)) S.ρ δ L := by
  let X (s : ℝ) := S.vertex + s • ray (S.β + θ)
  let Y (t : ℝ) := S.vertex + r • ray (S.β + t)
  refine ⟨h.mode.sector h.mode_nonneg h.mode_size,
    h.ground.sector h.ground_nonneg h.ground_size,r,θ,ray (S.β + θ),X,Y,?_,
    h.ground.positive _ _ h.positive,hr.1,hr.2,hm,rfl,ht.1,ht.2,rfl,rfl,ray_unit _,?_,?_,?_,?_⟩
  · intro t h'
    rw [h.mode.trace _ _ _ h']
    exact h.upper _ h'
  · simpa [X] using! ((hasDerivAt_id' r).smul_const (ray (S.β + θ))).const_add S.vertex
  · rw [ray_turn]
    simpa [Y] using! (((ray_deriv (S.β + θ)).scomp θ
      ((hasDerivAt_id' θ).const_add S.β)).const_smul r).const_add S.vertex
  · exact Eventually.of_forall fun t =>
      ⟨(h.mode.solution _ _ t θ (Ioo_subset_Icc_self ht)).symm,
       (h.ground.solution _ _ t θ (Ioo_subset_Icc_self ht)).symm⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
    exact ⟨(h.mode.solution _ _ r a (Ioo_subset_Icc_self ha)).symm,
      (h.ground.solution _ _ r a (Ioo_subset_Icc_self ha)).symm⟩

def amplitude (S : Chart) (f : Plane → ℝ) (Λ : ℝ) :=
  Arc.coeff (S.outer f) 0 / F S.ν (Λ*S.ρ^2)

lemma Classical.leading_eq (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1) :
    leading (h.sector h₀ h₁) = S.amplitude f Λ := by
  rw [leading,amplitude]
  exact congrArg (· / F S.ν (Λ*S.ρ^2))
    (Arc.coeff_congr (fun t ht => h.trace h₀ h₁ t ht) 0)

theorem Pair.vertex {R : Body} (h : S.Pair f g δ L Λ Γ) (hδ : 0 < δ)
    (ht : θ ∈ Ioo 0 (π/S.ν))
    (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), S.vertex + r • ray (S.β + θ) ∈ interior R.pts) :
    BesselValue R S.vertex f g (S.amplitude f Λ / S.amplitude g Γ) := by
  let X (r : ℝ) := S.vertex + r • ray (S.β + θ)
  have hx : Tendsto X (𝓝[>] (0:ℝ)) (𝓝 S.vertex) := by
    have hc : Continuous X := by unfold X; fun_prop
    simpa [X] using hc.continuousWithinAt (s := Ioi 0) (x := (0:ℝ)) |>.tendsto
  refine ⟨X,hx,hi,Or.inr ⟨h.mode.sector h.mode_nonneg h.mode_size,
    h.ground.sector h.ground_nonneg h.ground_size,S.ρ,δ,θ,L,S.radius_pos,hδ,?_,
    h.ground.positive _ _ h.positive,rfl,ht.1,ht.2,?_,?_,?_⟩⟩
  · intro t ht'
    rw [h.mode.trace _ _ _ ht']
    exact h.upper t ht'
  · rw [h.mode.leading_eq,h.ground.leading_eq]
  · exact Eventually.of_forall fun r => (h.mode.solution _ _ r θ (Ioo_subset_Icc_self ht)).symm
  · exact Eventually.of_forall fun r => (h.ground.solution _ _ r θ (Ioo_subset_Icc_self ht)).symm

end Chart
end Polygon.Capacity.Bessel

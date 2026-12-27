import Polygon.CapacityCornerModes
import Polygon.CapacityCornerInverse
import Polygon.CapacityCornerLipschitz

/-! The traces on the reference arc have a common bound, obtained
directly from the Lipschitz estimates for the Cartesian modes. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real MeasureTheory Dirichlet
open scoped NNReal

attribute [local instance] Dirichlet.separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}
    {L : ℝ≥0} {ρ δ : ℝ}

lemma outer_bound {S : Bessel.Chart} {f : Plane → ℝ}
    (hd : S.SmoothSides f) (hl : LipschitzOnWith L (S.outer f) (Icc 0 π)) :
    ∀ t ∈ Icc 0 π, |S.outer f t| ≤ L * π := by
  intro t ht
  have h := hl.dist_le_mul t ht 0 (left_mem_Icc.mpr pi_pos.le)
  have he : S.outer f 0 = 0 := by
    rw [Bessel.Chart.outer,hd.left _ (right_mem_Icc.mpr zero_le_one),zero_div]
  rw [he,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)

lemma patch_radius (hρ : 0 < ρ) (hδ : 0 < δ) (L : ℝ≥0) :
    ∃ ε > 0, ∀ r < ε, r < ρ/2 ∧ Expansion.modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2 := by
  let D := Expansion.modulus ρ (3*(L*π))
  have hd : 0 ≤ D := Expansion.modulus_nonneg hρ (by positivity)
  have hc := half_pos (firstBound_pos hδ L)
  have ht : ContinuousAt (fun r : ℝ => D*r) 0 := by fun_prop
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ x in 𝓝 (0:ℝ), D*x < firstBound δ L / 2 from
    ht.eventually (gt_mem_nhds (by simpa using hc))).filter_mono nhdsWithin_le_nhds |>.and
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (ρ/2) from Ioo_mem_nhdsGT (half_pos hρ))).exists
  exact ⟨ε,he.1,fun _ h => ⟨h.trans he.2,
    (mul_le_mul_of_nonneg_left h.le hd).trans hε.le⟩⟩

theorem Modes.patch (M : Modes F) {k j : ℕ} {S : Bessel.Chart} (hs : Fits (F.outer k) S)
    (hρ : S.ρ = ρ) (h₀ : ρ ≤ 1) (hj : eigen (P k) j * ρ^2 ≤ 1)
    (hg : eigen (P k) 0 * ρ^2 ≤ 1) (hm : δ ≤ M.u k 0 (S.point 1 (π/2)))
    {C D : ℝ≥0} (hc : RegularMode (F.outer k) (M.u k j) C)
    (hd : RegularMode (F.outer k) (M.u k 0) D)
    (hl : arcBound C ρ ≤ L) (hl' : arcBound D ρ ≤ L)
    {p : Plane} {r θ : ℝ} (hr : r ∈ Ioo 0 (ρ/2)) (ht : θ ∈ Ioo 0 (π/S.ν))
    (hu : Expansion.modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2)
    (hp : p = S.vertex + r • Bessel.ray (S.β + θ)) :
    SidePatch F k j (M.u k j) (M.u k 0) p ρ δ L := by
  subst ρ
  have hd' := hs.smoothSides hc (M.trace k j)
  have hΓ := hs.ground h₀ hd.lip (M.nonnegative k) hm
  exact ⟨S,r,θ,hs.inside,hd',hs.smoothSides hd (M.trace k 0),hj,hg,
    outer_bound hd' ((hs.angular_bound h₀ hc.lip).weaken hl),
    ⟨hΓ.lip.weaken hl',hΓ.nonneg,hΓ.mid⟩,rfl,hr,ht,hu,hp⟩

end Polygon.Capacity.Corner

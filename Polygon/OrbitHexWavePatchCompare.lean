import Polygon.OrbitHexWavePatchLift

/-! Equality of the true cosine flows on two domains sharing the local
region occupied by the wave through the time of observation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Spectral
open scoped InnerProductSpace

variable {K Q : Body} {χ φ : Plane → ℝ} {d T : ℝ}
    {v : Mass K} {y : Mass Q}

lemma diagonal_value (i : ℕ) (x : Mass Q) (t : ℝ) :
    ⟪basis Q i,propagate Q t x⟫_ℂ = cos (t*speed Q i) • ⟪basis Q i,x⟫_ℂ := by
  let L : Mass Q →L[ℂ] ℂ := innerSL ℂ (basis Q i)
  have he : L.comp (propagate Q t) = (↑(cos (t*speed Q i)):ℂ) • L := by
    apply ContinuousLinearMap.ext_on (s:=Set.range (basis Q))
    · rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,(basis Q).dense_span]
      rfl
    rintro _ ⟨j,rfl⟩
    change L (propagate Q t (basis Q j)) = (↑(cos (t*speed Q i)):ℂ) • L (basis Q j)
    rw [propagate_basis,map_smul]
    change _ • ⟪basis Q i,basis Q j⟫_ℂ = _ • ⟪basis Q i,basis Q j⟫_ℂ
    rw [orthonormal_iff_ite.mp (basis Q).orthonormal]
    by_cases h : i = j
    · subst j
      rfl
    rw [if_neg h,smul_zero,smul_zero]
  rw [Complex.real_smul]
  exact DFunLike.congr_fun he x

theorem compare (S : Shared K Q χ) (P : Layer χ φ d)
    (hχ : ∀ x ∈ interior K.pts, φ x < d → χ x = 1)
    (hv : ∀ᵐ x ∂volume, 0 < φ x → v.val x = 0)
    (hy : y.val = v.val) (ht : |T| < d) :
    (propagate K T v).val = (propagate Q T y).val := by
  have h₀ : Within χ v := by
    filter_upwards [hv,mass_iff.mp v.property] with x hx hm hn
    exact hχ x (by by_contra ht;exact hn (hm ht)) ((le_of_not_gt fun hp => hn (hx hp)).trans_lt
      ((abs_nonneg T).trans_lt ht))
  have hT : Within χ (propagate K T v) := by
    filter_upwards [separated P.smooth P.slope hv T,
      mass_iff.mp (propagate K T v).property] with x hx hm hn
    rw [zero_add] at hx
    exact hχ x (by by_contra ht;exact hn (hm ht)) ((le_of_not_gt fun hp => hn (hx hp)).trans_lt ht)
  obtain ⟨z,hz⟩ := lift S hT
  obtain ⟨B⟩ := multiplier S.smooth
  suffices z = propagate Q T y by rw [← hz,this]
  apply (basis Q).repr.injective
  apply lp.ext
  ext1 i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,diagonal_value]
  have hc (r : ℂ →L[ℝ] ℝ) :
      r ⟪basis Q i,z⟫_ℂ = r (cos (T*speed Q i) • ⟪basis Q i,y⟫_ℂ) := by
    rw [coefficient B hT hz,map_smul,coefficient B h₀ hy,mode B S P ht i v r hv,smul_eq_mul]
    ring
  exact Complex.ext (hc Complex.reCLM) (hc Complex.imCLM)

end Polygon.Hexagon.Packet.Energy.Patch

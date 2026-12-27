import Polygon.Chart

/-! Elementary variational estimates for the chosen definition of eigenvalues. -/
noncomputable section
namespace Polygon
open MeasureTheory Set

theorem admissible_nonneg {K : Body} {j : ℕ} {c : ℝ} (h : admissible K j c) :
    0 ≤ c := by
  obtain ⟨V, hV, hdim, h⟩ := h
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he : (v : Plane → ℝ) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp he
  obtain ⟨hu, hs, _, hE⟩ := h v v.property
  have hsq : Continuous (fun x => v.val x ^ 2) := hu.continuous.pow 2
  have hcp : HasCompactSupport (fun x => v.val x ^ 2) := by
    simpa [pow_two, Pi.mul_def] using (show HasCompactSupport (v.val * v.val) from hs.mul_right)
  have hpos : 0 < ∫ x, v.val x ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero hsq (hsq.integrable_of_hasCompactSupport hcp)
      (fun x => sq_nonneg _) (x := x) (pow_ne_zero _ hx)
  by_contra! hneg
  exact (mul_neg_of_neg_of_pos hneg hpos).not_ge
    ((integral_nonneg (fun x => sq_nonneg _)).trans hE)

theorem eigen_nonneg (K : Body) (j : ℕ) : 0 ≤ eigen K j :=
  Real.sInf_nonneg fun _ hc => admissible_nonneg hc

theorem eigen_mono {P K : Body} (h : P.pts ⊆ K.pts) (j : ℕ)
    (hex : ∃ c, admissible P j c) : eigen K j ≤ eigen P j := by
  have hlower : BddBelow {c | admissible K j c} :=
    ⟨0, fun _ hc => admissible_nonneg hc⟩
  apply le_csInf (show {c | admissible P j c}.Nonempty from hex)
  intro c hc
  obtain ⟨V, hV, hd, H⟩ := hc
  apply csInf_le hlower
  refine ⟨V,hV,hd,?_⟩
  intro u hu
  obtain ⟨a,b,d,e⟩ := H u hu
  exact ⟨a,b,d.trans (interior_mono h),e⟩

theorem variationalFacts (trial : ∀ K j, ∃ c, admissible K j c)
    (strict : ∀ {P K : Body}, P.pts ⊆ K.pts → eigen K 0 = eigen P 0 → K.pts = P.pts) :
    SpectrumFacts where
  nonneg := eigen_nonneg
  domain := fun h j => eigen_mono h j (trial _ j)
  strict := strict

end Polygon

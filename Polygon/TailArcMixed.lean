import Polygon.TailArcMixedActive
import Polygon.TailArcMixedForm

/-! The mixed-area identity for a cyclic fan with arbitrary distinct
normal gaps, as long as its edges retain strictly positive length.
The offsets of either polygon are allowed to have either sign. -/

noncomputable section
namespace Polygon.CornerRate.Cyclic
open Set Real Tangential MeasureTheory Erosion

variable {n : ℕ} {θ δ : Fin n → ℝ} (F : Cyclic θ δ) {h : Fin n → ℝ}

private lemma offset_positive (hp : ∀ i, 0 < F.edgeLength h i) (hh : ∀ i, 0 < h i) :
    volume.real {x | ∀ i, face (θ i) x ≤ h i} = F.offsetArea h := by
  let S := range (F.sideVertex h)
  have hs (i : Fin n) : support S (θ i) = h i := F.support_corners hp i
  have ha : {x | ∀ i, face (θ i) x ≤ h i} = fanOuter θ S := by
    simp only [fanOuter, hs]
  have hc : IsCompact S := (finite_range _).isCompact
  have he : S.Nonempty := ⟨_, mem_range_self F.nonempty.some⟩
  rw [ha, F.area_fan hc he (fun i => (hh i).trans_eq (hs i).symm),
    ← F.offsetArea_support, show (fun i => support S (θ i)) = h from funext hs]

/-- Compute the area for signed offsets by moving the origin to the
mean of the adjacent support intersections. -/
theorem offset_area (hp : ∀ i, 0 < F.edgeLength h i) :
    volume.real {x | ∀ i, face (θ i) x ≤ h i} = F.offsetArea h := by
  obtain ⟨q,hq⟩ := F.interior_point hp
  let g := fun i => h i - face (θ i) q
  have hg (i : Fin n) : 0 < F.edgeLength g i := by
    have he := F.edge_sub h (fun j => face (θ j) q) 1 i
    simp only [one_mul, F.edge_plane, sub_zero] at he
    exact (hp i).trans_eq he.symm
  have ht : {x | ∀ i, face (θ i) x ≤ g i} =
      (fun x => x+q) ⁻¹' {x | ∀ i, face (θ i) x ≤ h i} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, g, map_add, le_sub_iff_add_le]
  have ha := F.offset_positive hg (fun i => sub_pos.mpr (hq i))
  rw [ht, Measure.real_def, measure_preimage_add_right] at ha
  exact ha.trans (F.offsetArea_translate h q)

variable {K : Body} {H : Set Plane} {b : ℝ}

lemma erode_offsets (hK : K.pts = {x | ∀ i, face (θ i) x ≤ h i})
    (hc : IsCompact H) (hne : H.Nonempty) (hb : 0 ≤ b) :
    erode K.pts b (convexHull ℝ H) =
      {x | ∀ i, face (θ i) x ≤ h i - b * support H (θ i)} := by
  rw [← Erosion.hull K.convex, hK]
  ext x
  constructor
  · intro hx i
    obtain ⟨y, hy, he, _⟩ := support_max hc hne (θ i)
    have hw : face (θ i) (x + b • y) ≤ h i := hx y hy i
    rw [map_add, map_smul, smul_eq_mul, he] at hw
    exact le_sub_iff_add_le.mpr hw
  intro hx y hy i
  have hw := (support_max hc hne (θ i)).choose_spec.2.2 y hy
  rw [map_add, map_smul, smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hb)).trans
    (le_sub_iff_add_le.mp (hx i))

/-- Exact pathwise erosion formula under the no-collapse condition. -/
theorem mixed (hK : K.pts = {x | ∀ i, face (θ i) x ≤ h i})
    (hp : ∀ i, 0 < F.edgeLength h i) (hc : IsCompact H) (hne : H.Nonempty) (hb : 0 ≤ b)
    (hs : ∀ i, b * (F.left H i + right θ δ H i) < F.edgeLength h i) :
    volume.real (erode K.pts b (convexHull ℝ H)) =
      area K - b * (∑ i, F.edgeLength h i * support H (θ i)) + b^2 * fanSum θ δ H := by
  have hl (i : Fin n) : 0 < F.edgeLength (fun j => h j - b * support H (θ j)) i := by
    rw [F.edge_sub h (fun j => support H (θ j)), F.edge_support]
    exact sub_pos.mpr (hs i)
  rw [erode_offsets hK hc hne hb, F.offset_area hl, area, hK, F.offset_area hp,
    F.offsetArea_sub h (fun j => support H (θ j)), F.offsetArea_support]

end Polygon.CornerRate.Cyclic

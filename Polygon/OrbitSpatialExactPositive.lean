import Polygon.OrbitSpatialExactGap

/-! # No transverse displacement attains the longitudinal minimum -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
namespace CornerPlan

variable {b u p z : Samples k}

theorem developed_bound (G : CornerPlan e T X) (hb : ∀ i, b i^2 = 1)
    (hp : ∀ i, 0 < p i) (u z : Samples k) :
    Longitudinal.pair u p ≤ G.developedAction b u p z := by
  unfold Longitudinal.pair developedAction
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
  linarith [(G.gap_bound i _ (u (previous i)) (u i) (z (previous i)) (z i) (hb i)).1]

theorem developed_strict (G : CornerPlan e T X) (hc : G.cuts.Nonempty)
    (hb : ∀ i, b i^2 = 1) (hp : ∀ i, 0 < p i) (u : Samples k) (hz : z ≠ 0) :
    Longitudinal.pair u p < G.developedAction b u p z := by
  refine lt_of_le_of_ne (G.developed_bound hb hp _ _) ?_
  intro he
  let d i := G.developedGap (b i) (u (previous i)) (u i) (z (previous i)) (z i) i
  let f i := p i * (u i - u (previous i))
  let g i := p i * (d i - T i)
  have hle (i) (_ : i ∈ Finset.univ) : f i ≤ g i := by
    refine mul_le_mul_of_nonneg_left ?_ (hp i).le
    unfold d
    linarith [(G.gap_bound i _ (u (previous i)) (u i) (z (previous i)) (z i) (hb i)).1]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp he
  have hstep (i) : (i ∈ G.cuts → z i = 0) ∧ (z (previous i) = 0 → z i = 0) := by
    apply (G.gap_bound i _ (u (previous i)) (u i) (z (previous i)) (z i) (hb i)).2
    have hi : u i - u (previous i) = d i - T i :=
      mul_left_cancel₀ (hp i).ne' (heq i (Finset.mem_univ _))
    unfold d at hi
    linarith
  obtain ⟨i,hi⟩ := hc
  exact hz (propagate_frame z i ((hstep i).1 hi) fun j => (hstep j).2)

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

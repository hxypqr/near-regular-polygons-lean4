import Polygon.OrbitHexWaveSommerfeldRadialDomain

/-! Local one-dimensional control of a two-dimensional sector integral.
All constants and integration neighborhoods are independent of the displacement. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real MeasureTheory Set Filter Topology Metric OrbitMark OrbitFactor Shear Shear.Billiard Angular
variable {n : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {p : Plane} {i : Fin n} {d r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {δ : ℝ}

theorem RadialPatch.bound (H : RadialPatch hn hK i p d δ)
    {z : space n} (hz : z ∈ closedBall 0 δ) (hr : 0 < r) (hrδ : r ≤ δ)
    {f : Plane → E} (hf : IntegrableOn f (interior (body hn hK z).pts))
    (hs : Function.support f ⊆ closedBall p δ) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ y ∈ closedBall p d, y ∈ interior (body hn hK z).pts →
      ‖∫ u in Icc (-r) r, (Radial.weight hr u * (exp u)^2) •
        f (Radial.point (point (i+1) z) y u)‖ ≤ B) :
    ‖∫ y in interior (body hn hK z).pts, f y‖ ≤ B * volume.real (closedBall p d) := by
  refine Radial.bound hr isOpen_interior.measurableSet hf
    (isCompact_closedBall p d).measure_lt_top ?_ hB he
  intro y u hu hy
  exact H z hz u (Icc_subset_Icc (neg_le_neg hrδ) hrδ hu) y (hs hy)

theorem radial_local (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hK : Regular n K)
    (hpos : 0 < dist p (tip (i+1))) (hp : dist p (tip (i+1)) < 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d δ : ℝ, 0 < d ∧ d ≤ ε ∧ 0 < δ ∧ δ ≤ d ∧
      RadialDomain hn hK i p d ∧ RadialPatch hn hK i p d δ := by
  obtain ⟨a,ha,he⟩ := radial_domain h₅ hn hK (dist_pos.mp hpos) hp
  have hd := lt_min ha hε
  have h := he.mono (min_le_left a ε)
  obtain ⟨δ,hδ,hδ',hf⟩ := h.patch hd
  exact ⟨min a ε,δ,hd,min_le_right ..,hδ,hδ',h,hf⟩

end Polygon.Transfer.NormalForm.Sectors


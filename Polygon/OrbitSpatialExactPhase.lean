import Polygon.OrbitSpatialMidpoint
import Polygon.OrbitWordParamConeJetPath
import Polygon.OrbitWordParamConeEulerBand
import Polygon.OrbitHexWaveSommerfeldSlotDiagonal

/-! # A common oscillatory phase for mixed direct and strict paths

Every direct step contributes one inverse square root of the semiclassical
scale. The strict step keeps the exact retarded amplitude, including the
error term after removal of its leading diffraction coefficient. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Beam

variable {ι : Type} [DecidableEq ι]

def pathLength (B : ι → Beam N) (J : Finset ι) (u : space N)
    (l : ι → Image) (i : ι) (x y : Plane) : ℝ :=
  if i ∈ J then trail (B i).edge u x y (l i).1 (l i).2
  else cornerTime u (B i).edge x y

def leadingFactor (B : ι → Beam N) (J : Finset ι) (W : ι → Slab)
    (u : space N) (h : ℝ) (l : ι → Image) (i : ι) (x y : Plane) (p : ℝ) : ℂ :=
  if i ∈ J then sign (l i) * (W i).semiAmplitude h (trail (B i).edge u x y (l i).1 (l i).2) p
  else vertexLead (W i) (B i).edge (u,x,y)

def residualFactor (B : ι → Beam N) (J : Finset ι) (W : ι → Slab)
    (u : space N) (h : ℝ) (T : ι → ℝ) (i : ι) (x y : Plane) (p : ℝ) : ℂ :=
  if i ∈ J then 0 else tipResidual (W i) (B i).edge h p (T i) (u,x,y)

def fullFactor (B : ι → Beam N) (J : Finset ι) (W : ι → Slab)
    (u : space N) (h : ℝ) (T : ι → ℝ) (l : ι → Image) (i : ι) (x y : Plane) (p : ℝ) :=
  leadingFactor B J W u h l i x y p + residualFactor B J W u h T i x y p

theorem mixed_phase (B : ι → Beam N) (J : Finset ι) (W : ι → Slab)
    (u : space N) (hh : 0 < h) (T : ι → ℝ) (l : ι → Image)
    (i : ι) (x y : Plane) (p : ℝ) :
    mixed B J W u h T l i x y p =
    (if i ∈ J then (√h : ℂ)⁻¹ else 1) * phase (p/h * (pathLength B J u l i x y - T i)) *
      fullFactor B J W u h T l i x y p := by
  by_cases hi : i ∈ J
  · simp only [mixed,fullFactor,leadingFactor,residualFactor,pathLength,if_pos hi,
      add_zero,pulse,Slab.semi_phase _ hh]
    ring
  simp only [mixed,fullFactor,leadingFactor,residualFactor,pathLength,if_neg hi,
    actual_eq,tipResidual,tipFront,vertexLead,one_mul]
  rw [mul_add,mul_inv_cancel_left₀ (show phase (p/h *
    (cornerTime u (B i).edge x y - T i)) ≠ 0 from Complex.exp_ne_zero _),add_sub_cancel]

variable [Fintype ι]

def action (B : ι → Beam N) (J : Finset ι) (u : space N) (T : ι → ℝ)
    (l : ι → Image) (X Y : ι → Plane) (Q : ι → ℝ) :=
  ∑ i, Q i * (pathLength B J u l i (X i) (Y i) - T i)

theorem mixed_product_phase (B : ι → Beam N) (J : Finset ι) (W : ι → Slab)
    (u : space N) (hh : 0 < h) (T : ι → ℝ) (l : ι → Image)
    (X Y : ι → Plane) (Q : ι → ℝ) :
    (∏ i, mixed B J W u h T l i (X i) (Y i) (Q i)) =
      (√h : ℂ)⁻¹ ^ J.card * phase (action B J u T l X Y Q / h) *
        ∏ i, fullFactor B J W u h T l i (X i) (Y i) (Q i) := by
  simp_rw [mixed_phase B J W u hh,Finset.prod_mul_distrib,phase_product]
  rw [← Finset.prod_filter,show Finset.univ.filter (fun i => i ∈ J) = J by ext; simp,
    Finset.prod_const]
  simp only [action,Finset.sum_div,div_mul_eq_mul_div]

end Beam
end Polygon.Transfer.NormalForm.Sectors

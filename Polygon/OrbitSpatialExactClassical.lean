import Polygon.OrbitSpatialExactRate

/-! # Full classical phase and amplitude after truncation -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)

def classicalFactor (k : ℕ) (z : space N) (h : ℝ) : Pulse S :=
  fun i x y p => if hi : i ∈ J then
    Beam.sign (l i) * (Y.slotApertures Z S i).semiAmplitude h
      (trail (Y.A.edge (w i)) z x y (l i).1 (l i).2) p
  else Slab.symbol (fun j => (V i hi).coeff j (z,x,y)) k (p/h)

theorem truncated_phase (k : ℕ) (z : space N) (hh : 0 < h) (i : Fin (S.degree+1))
    (x y : Plane) (p : ℝ) :
    let B := beams (Y.A.edge ∘ w) (elapsed P S) X
    Y.truncatedPath Z S w X J V l k z h i x y p =
      (if i ∈ J then (√h:ℂ)⁻¹ else 1) *
      phase (p/h * (Beam.pathLength B J z l i x y - elapsed P S i)) *
      Y.classicalFactor Z S w J V l k z h i x y p := by
  intro B
  by_cases hi : i ∈ J
  · simp only [truncatedPath,dif_pos hi,Beam.signed,Beam.pulse,Slab.semi_phase _ hh,
      Beam.pathLength,if_pos hi,classicalFactor,B,beams,Function.comp_apply]
    ring
  simp only [truncatedPath,dif_neg hi,VertexSeries.packetAt,Beam.pathLength,if_neg hi,
    one_mul,classicalFactor]
  rfl

def classicalDensity (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (h : ℝ)
    (v : CycleSpace S.degree) :=
  phase (Y.slotPhase S w X J l z v / h) * (Y.slotPacket C D K z S w).amplitude v *
    ∏ i, Y.classicalFactor Z S w J V l k z h i (v.1 (previous i)) (v.1 i) (v.2 i)

theorem truncated_field (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (hh : 0 < h)
    (v : CycleSpace S.degree) :
    Y.imageField C D K h S w (Y.truncatedPath Z S w X J V l k z h) v =
      slotScale S J h * Y.classicalDensity Z S w X J V l C D K k z h v := by
  simp only [imageField,truncated_phase Y Z S w X J V l k z hh,Finset.prod_mul_distrib,
    phase_product]
  rw [← Finset.prod_filter,show Finset.univ.filter (fun i => i ∈ J) = J by ext; simp,
    Finset.prod_const]
  simp only [classicalDensity,slotPhase,Beam.action,Finset.sum_div,div_mul_eq_mul_div,
    slotPacket,slotScale]
  ring

theorem truncated_integral (C D : Cutoff) (x : space N) (k : ℕ) (hh : 0 < h) (s : ℝ) :
    Y.truncatedValue Z S w X J V l C D x k h s = slotScale S J h *
      ∫ v, Y.classicalDensity Z S w X J V l C D (domain hn hR x h s) k (h • s • x) h v := by
  rw [truncatedValue,imageIntegral,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (Y.truncated_field Z S w X J V l C D _ k _ hh))

end Mesh
end Polygon.Transfer.NormalForm.Sectors

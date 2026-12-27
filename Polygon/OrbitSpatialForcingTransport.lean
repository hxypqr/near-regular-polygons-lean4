import Polygon.OrbitSpatialForcingPass
import Polygon.OrbitSpatialWaveTubeBand

/-! # Retained rays supply every physical chart and the terminal phase gap -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma retained (H : Arena z K) {b : ℝ} (ht : Transport z K r b T x ξ) :
    let ρ := min r 1 * b / 64
    ∃ (c w : List (Fin n)) (p v y d : Plane) (i j : Option (Fin n)),
      Lift z K x ξ c p v ∧ PhysicalSweep z K p v T w y d ∧
      diskChart z K p ρ i ∧ diskChart z K y ρ j ∧
      (∀ s ∈ Icc (0:ℝ) T, ∃ q F u', PhysicalSweep z K p v s q F u' ∧ FlatDisk z K F ρ) ∧
      (∀ l : List (Fin n), l.length ≤ 1 → ∀ q : Plane, dist y q ≤ r*b/32 →
        ∀ j : Fin n, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*b/32 < ‖fderiv ℝ (Angular.phase y (‖ξ‖ • d) (Path.iso z l (point j z)) η) q‖) := by
  intro ρ
  obtain ⟨c,p,v,J,w,y,d,hw,_,hf,he⟩ := ht
  have ht := hw.sweep.nonnegative
  obtain ⟨_,_,_,_,_,hs,hi,_⟩ := hf 0 (left_mem_Icc.mpr ht)
  obtain ⟨rfl,rfl,rfl⟩ := hs.zero rfl
  obtain ⟨_,_,_,_,_,hl,hj,_⟩ := hf T (right_mem_Icc.mpr ht)
  rw [(hl.unique_position H hw).1] at hj
  obtain ⟨i,h₁⟩ := chart_of_flat hi
  obtain ⟨j,h₂⟩ := chart_of_flat hj
  refine ⟨c,w,_,_,y,d,i,j,J,hw,h₁,h₂,?_,he⟩
  intro s hs
  obtain ⟨q,_,F,u',_,hq,hF,_⟩ := hf s hs
  exact ⟨q,F,u',hq,hF⟩

lemma retained_scale {b h : ℝ} (m : ℕ) (hb : 0 < b) (hh : h ∈ Ioc (0:ℝ) 1) :
    b*√h ≤ b * h^angleExponent m := by
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
    (sub_le_self _ (by positivity))) hb.le

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

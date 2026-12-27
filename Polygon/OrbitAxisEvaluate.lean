import Polygon.OrbitAxisJoined
import Polygon.OrbitAxisRecord
import Polygon.OrbitMobileAtlas

/-! # Exact stationary coefficient of the signed physical fronts

The seam isometry acts on the input of the next link. Its parity is
the odd Dirichlet extension weight. The weight and the first variation
are those of the very same unfolded path. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Set Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular


open MeasureTheory
namespace Join
variable (J : G.Join)

def product (v : CycleSpace k) : ℂ :=
  (J.parity : ℂ) * ∏ i, G.physicalFront (v.2 i) i
    (Path.iso 0 (J.word (previous i)) (v.1 (previous i))) (v.1 i)

lemma axis_product (H : G.Located R) (hu : G.Spaced u) (ρ : ℝ) :
    J.product (frame X G.entering H.unit ((u,fun _ => ρ),0)) =
      (J.parity:ℂ) * ∏ i, G.localFront u ρ G.factors i := by
  have he : frame X G.entering H.unit ((u,fun _ => ρ),0) = (G.arriveAt u,fun _ => ρ) := by
    simp only [frame_apply,Pi.zero_apply,zero_smul,add_zero]
    rfl
  rw [he,product]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [arriveAt,J.ray]
  exact H.front_value hu _ i

variable {r : ℕ} [NeZero r] (hc : G.cuts.card = r)

theorem principal (H : G.Located R) (hu : G.Spaced u) (hb : ∀ i, b i ^ 2 = 1)
    (C : Cutoff) (ρ : ℝ) :
    Longitudinal.base k • (phase (((k:ℝ)+1)*π/4) *
      ((√(Gram.matrix (G.graphForm b) ((u,fun _ => ρ),0)).det)⁻¹ •
        ((C.chi r ρ:ℂ) * J.product (frame X G.entering H.unit ((u,fun _ => ρ),0))))) =
      CircuitFamily.scalar r 1 * ↑(flux hc (J.arm hc) * C.band.weight ρ) := by
  rw [J.axis_product H hu,←J.signed_flux hc]
  have ht := hu.reduce hc hb ρ C G.factors
  simp only [Complex.ofReal_mul,Complex.real_smul] at ht ⊢
  linear_combination (norm := ring) (J.parity:ℂ) * ht

theorem coefficient_at (H : G.Located R) (hn : 3 ≤ n)
    (hb : ∀ i, b i ^ 2 = 1) (C : Cutoff) (x : space n) (s : ℝ)
    (a : ℝ × ℝ → CycleSpace k → ℂ) (v : ℝ × ℝ) (d : ℝ)
    (hu : d ≠ 0 → G.Spaced (fun _ => v.1))
    (ha : let w := frame X G.entering H.unit (axis k v)
          a (0,s) w = d • ((C.chi r v.2:ℂ) * J.product w)) :
    Longitudinal.base k • (phase (((k:ℝ)+1)*π/4) * J.coefficient b
      (frame X G.entering H.unit) x a s (axis k v)) =
    d • (CircuitFamily.scalar r 1 * (flux hc (J.arm hc) • (C.band.weight v.2 •
      phase (v.2 * ArmRecord.first (label hc) (J.arm hc) (s • x))))) := by
  dsimp only at ha
  rw [Join.coefficient,ha]
  by_cases hd : d = 0
  · simp [hd]
  have ht := J.principal hc H (hu hd) hb C v.2
  have hv : ArmRecord.first (label hc) (J.arm hc) (s • x) =
      s * J.variation (fun _ => 1) x := by
    rw [← J.variation_arm hc H hn,map_smul]
    rfl
  rw [hv,show v.2 * (s * J.variation (fun _ => 1) x) =
    s * v.2 * J.variation (fun _ => 1) x by ring]
  simp only [Longitudinal.axis,Complex.ofReal_mul,Complex.real_smul] at ht ⊢
  linear_combination (norm := ring) (d:ℂ) * phase (s * v.2 * J.variation (fun _ => 1) x) * ht

end Join

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

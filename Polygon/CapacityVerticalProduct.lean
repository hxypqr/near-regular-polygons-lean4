import Polygon.CapacityColumn

/-! Verification of the column condition for an actual vertical
extension η(x,y) z(x) on the inner part of the rectangle. No global
differentiability of the trace is required. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter

variable {t : Strict.Vector} {z : ℝ → ℝ} {c v : Plane} {r d L : ℝ}

def VerticalProduct (t : Strict.Vector) (c v : Plane) (z : ℝ → ℝ) (r d L : ℝ) : Prop :=
  ∃ (S : Set (ℝ × ℝ)) (η : ℝ → ℝ → ℝ), S ⊆ box r d ∧
    ∀ᵐ p ∂volume.prod volume,
      (p ∉ S → t (frame c v p) = 0) ∧
      (p ∈ S →
        DifferentiableAt ℝ z p.1 ∧
        DifferentiableAt ℝ (fun x => η x p.2) p.1 ∧
        |η p.1 p.2| ≤ L ∧
        |deriv (fun x => η x p.2) p.1| ≤ L ∧
        |deriv (η p.1) p.2| ≤ L ∧
        t (frame c v p) = deriv (fun x => η x p.2 * z x) p.1 • turn v -
          deriv (fun y => η p.1 y * z p.1) p.2 • v)

theorem VerticalProduct.columns (h : VerticalProduct t c v z r d L) (hL : 0 ≤ L) :
    Columns t c v z r d L := by
  obtain ⟨S,η,hS,hh⟩ := h
  refine ⟨S.indicator (fun p => deriv (fun x => η x p.2) p.1),
    S.indicator (fun p => η p.1 p.2),S.indicator (fun p => deriv (η p.1) p.2),?_⟩
  filter_upwards [hh] with p hp
  refine ⟨fun hx => hp.1 (fun hy => hx (hS hy)),fun _ => ?_⟩
  by_cases h : p ∈ S
  · obtain ⟨hz,hη,hq,hp',hl,ht⟩ := hp.2 h
    simp only [indicator_of_mem h]
    refine ⟨hp',hq,hl,?_⟩
    rw [ht,deriv_fun_mul hη hz,deriv_mul_const_field]
  simp [indicator_of_notMem h,hp.1 h,hL]

end Polygon.Capacity.Side

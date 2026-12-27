import Polygon.OrbitSpatialAngularTelescope

/-! # Loss from the unmatched sides and the gain from the remaining narrow windows -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {X Y Z : Fin (m+4) → Op}

def penalty (m : ℕ) (R : ℝ) := ((m:ℝ)+4) * (R * cost m R R)

theorem truncation (b : HilbertBasis ι ℂ Ambient) (hh : 0 < h) (hr : 0 ≤ R)
    (hx : ControlledWord R (R/h) X) (hy : ControlledWord R (R/h) Y)
    (he : LocalError X Y (R*h^(target (m+3)+1))) :
    ‖total b X - total b Y‖ ≤ penalty m R * h^(target (m+3)) := by
  refine (telescope b hr (div_nonneg hr hh.le) hx hy he).trans (le_of_eq ?_)
  rw [Real.rpow_add hh,Real.rpow_one]
  unfold penalty cost
  field_simp

def majorant (m : ℕ) (R : ℝ) := penalty m R + penalty m R + R^(m+3)

theorem product_estimate (b : HilbertBasis ι ℂ Ambient) (hh : 0 < h) (hr : 0 ≤ R)
    (hx : ControlledWord R (R/h) X) (hy : ControlledWord R (R/h) Y)
    (hz : ControlledWord R (R/h) Z)
    (he : LocalError X Y (R*h^(target (m+3)+1)))
    (hf : LocalError Y Z (R*h^(target (m+3)+1)))
    (hg : ControlledWord (R*h^(angleExponent (m+3))) (R*h^(2*angleExponent (m+3)-1)) Z) :
    ‖total b X‖ ≤ majorant m R * h^(target (m+3)) := by
  have hxy := truncation b hh hr hx hy he
  have hyz := truncation b hh hr hy hz hf
  have hz' : ‖total b Z‖ ≤ R^(m+3)*h^(target (m+3)) := by
    refine clipped b hh hr (List.length_ofFn (f:=Z)) (by omega) ?_
    intro A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hg i
  unfold majorant
  rw [add_mul,add_mul]
  refine (norm_le_norm_sub_add (total b X) (total b Z)).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (total b Y) _).trans
      (add_le_add hxy hyz)) hz')

end Polygon.Transfer.NormalForm.Sectors.Angular

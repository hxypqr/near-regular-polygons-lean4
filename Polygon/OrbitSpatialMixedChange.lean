import Polygon.OrbitSpatialRadialPair

/-! # Split a moving corner plan into internal and radial nonstationarity -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
open scoped ContDiff
variable {k : ℕ}

open Angular
namespace CornerPlan
variable {e : Fin (k+1) → Fin N} {T : Fin (k+1) → ℝ}
    {X : Fin (k+1) → Plane} {F : CornerPlan e T X} {i : Fin (k+1)}


def InternalChange (F : CornerPlan e T X) (hn : 3 ≤ N) (hR : Regular N R) :=
  ∃ i, i ∉ F.cuts ∧ i+1 ∉ F.cuts ∧ Sliding hn hR X (developments e F.image) i 1 1

def RadialChange (F : CornerPlan e T X) :=
  ∃ i, (i ∈ F.cuts ∧ 0 < F.radialSlope i (tip (e i+1))) ∨
    (i+1 ∈ F.cuts ∧ 0 < F.radialSlope i (tip (e (i+1)+1)))

theorem Located.changes (h : F.Located R) (hr : 0 < r)
    (hx : ∀ i, X i ∈ outerRegion N (body hn hR 0) r) (hv : F.Varies R) :
    F.InternalChange hn hR ∨ F.RadialChange := by
  obtain ⟨i,d,hd,hv⟩ := hv
  obtain ⟨ha,hb⟩ := h.radial_pos hv
  by_cases hi : i ∈ F.cuts
  · rw [before,if_pos hi] at ha
    exact .inr ⟨i,.inl ⟨hi,ha⟩⟩
  by_cases hj : i+1 ∈ F.cuts
  · rw [after,if_pos hj] at hb
    exact .inr ⟨i,.inr ⟨hj,hb⟩⟩
  have hd' : ∀ᶠ u : ℝ in 𝓝 0, X i + u • d ∈ (body hn hR 0).pts := by
    rw [regular_zero hn hR]
    exact hd
  refine .inl ⟨i,hi,hj,sliding_of_good hr (hx i) hd' ?_⟩
  have hh : routeFoci 0 (developments e F.image) X i 1 1 =
      (X i,F.before i,F.after i,1,1) := by
    simp only [routeFoci,before,after,if_neg hi,if_neg hj]
  rw [hh]
  have h₁ := h.ne_before i
  have h₂ := h.ne_after i
  refine ⟨h₁,h₂,one_ne_zero,one_ne_zero,?_⟩
  rw [imbalance_unit,one_smul,one_smul,inner_add_left]
  exact fun he => hv (((dist_first h₁ d).add (dist_first h₂ d)).deriv.trans he)

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

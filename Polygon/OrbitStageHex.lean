import Polygon.OrbitStageCircuit

/-! # Uniform short paths for the three-arm hexagon circuits -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open Hexagon Hexagon.Physical

lemma hex_record {w : List (Fin 6)} (hf : HexCurve.Recorded R q w p v a f) :
    FamilyCurve.Recorded R q w p v a f := by
  induction w generalizing p v a f with
  | nil => exact hf
  | cons i w ih =>
    obtain ⟨b,g,hb,hp,hg,rfl⟩ := hf
    exact ⟨b,g,hb,hp,ih hg,rfl⟩

lemma hex_arm (hR : Regular 6 R) {A : Leg 6} (hf : HexCurve.Along R A f) :
    ∃ V, Motion 6 R (tip A.start) (tip A.finish) (A.length 0) 1 f V := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact along (by decide) hR (A:=A) ⟨g,hex_record hg,rfl⟩

theorem hex_loop (hR : Regular 6 R) {D : Circuit 6 3} (h : HexCurve.Follows R D L f) :
    ∀ᶠ d in 𝓝 (0:ℝ), LocalPath 6 R L d f := by
  have hl := h.length
  obtain ⟨g,hg,rfl⟩ := h.route
  obtain ⟨V₀,h₀⟩ := hex_arm hR (hg 0)
  obtain ⟨V₁,h₁⟩ := hex_arm hR (hg 1)
  obtain ⟨V₂,h₂⟩ := hex_arm hR (hg 2)
  rw [show (D.legs 0).finish = (D.legs 1).start from D.joins 1] at h₀
  rw [show (D.legs 1).finish = (D.legs 2).start from D.joins 2] at h₁
  rw [show (D.legs 2).finish = (D.legs 0).start from D.joins 0] at h₂
  rw [totalLength,Fin.sum_univ_three] at hl
  rw [← hl]
  have hi (j : Fin 6) : tip j ∉ interior R.pts := ((regular (by decide) hR).vertex_frontier j).2
  exact ((h₀.join h₁ (hi _)).join h₂ (hi _)).loop (hi _)

theorem fitting_hex (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12) :
    ∃ d : ℝ, 0 < d ∧ ∀ P : Subdivision hn hR (baseLength (trials j)), P.t+P.t < d →
      ∀ {ℓ T} (A : HexSamples P ℓ T), HexFitted A := by
  obtain ⟨g,hg⟩ := HexCurve.family_curves hR j
  have hu := eventually_all.mpr fun i => hex_loop hR (hg i)
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp hu
  refine ⟨d,hd,fun P hp {ℓ T} A => fit_hex (A:=A) (fun i => ?_)⟩
  rw [← (hg i).unique (A.physical i)]
  refine hh _ ?_ i
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (add_pos P.pos P.pos)]
  exact hp

end Stage
end Polygon.Transfer.NormalForm.Sectors

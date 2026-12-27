import Polygon.OrbitDensityPiece

/-! # Axis formula for an actual localized symbol -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}


namespace Subordinate
variable {c : Y.Center} {U : c.Box} {V : Y.SeriesBundle Z c.S c.w c.J}
    {g : c.Gate} {b : c.Field → ℝ} (A : c.Subordinate U V C D g b)

def piece {r : ℕ} {𝒰 : ∀ c : Y.Center, c.Box} (H : c.Subordinate (𝒰 c) V C D g b)
    (x : space N) (k : ℕ) (hr : r ≤ c.order) : Y.Piece 𝒰 x r :=
  ⟨c,c.sectionSymbol x V C D k g b,H.symbol_smooth x k,hr⟩

include A

lemma spacing_of_mask (v : ℝ × ℝ) (h : c.sectionMask g b v ≠ 0) :
    c.A.Spaced (fun _ => v.1) :=
  A.spacing v (subset_tsupport b (fun he => h (by simp [sectionMask,he])))

lemma mask_compact : HasCompactSupport (c.sectionMask g b) := by
  let proj : Variables c.S.degree → ℝ × ℝ := fun u => (u.1.1 0,u.1.2 0)
  have hk := U.compact.image (f:=proj) (by unfold proj;fun_prop)
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro v hv
  refine ⟨Longitudinal.axis c.S.degree v,A.box 0 0 _ ?_,rfl⟩
  exact subset_tsupport b (fun he => hv (by simp [sectionMask,axisSite,he]))

theorem mask_diff : ContDiff ℝ ∞ (c.sectionMask g b) := by
  let f : ℝ × ℝ → c.Field := fun v => (0,0,c.axisSite v)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk (contDiff_const.prodMk c.axis_diff)
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : f v ∈ tsupport b
  · exact ((A.smooth.comp hf).contDiffAt).mul
      (Complex.reCLM.contDiff.contDiffAt.comp v ((A.local_gate _ hv).comp v hf.contDiffAt))
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(hf.continuous.tendsto v).eventually
    ((isClosed_tsupport b).isOpen_compl.mem_nhds hv)] with u hu
  have he : b (0,0,c.axisSite u) = 0 := image_eq_zero_of_notMem_tsupport hu
  simp [sectionMask,he]

theorem readout (h : c.Flat) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (x : space N) (k : ℕ) (s : ℝ) (v : ℝ × ℝ) :
    let y := c.F (Longitudinal.axis c.S.degree v)
    c.sectionSymbol x V C D k g b (0,s) y =
      c.sectionMask g b v • (slotFrequency c.S C D y.2 * c.join.product y) := by
  change c.sectionSymbol x V C D k g b (0,s) (c.axisSite v) =
    c.sectionMask g b v • (slotFrequency c.S C D (c.axisSite v).2 * c.join.product (c.axisSite v))
  simp only [sectionSymbol,raw,weighted,zero_smul,sectionMask,Complex.real_smul,Complex.ofReal_mul]
  by_cases hb : b (0,0,c.axisSite v) = 0
  · simp [hb]
  have he := subset_tsupport b hb
  rw [A.real _ he]
  by_cases hg : g 0 (c.axisSite v).1 = 0
  · simp [hg]
  rw [c.zero_axis h hz V C D k (A.spacing _ he) (A.room _ he) (A.touch _ he hg),mul_assoc]

end Subordinate
end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors

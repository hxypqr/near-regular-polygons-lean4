import Polygon.OrbitDensityFree

/-! # A local chart using an arbitrary smooth spatial gate and real cutoff -/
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
variable (c : Y.Center)
open Mobile

abbrev Field := AmbientPhase N c.S.degree
abbrev Gate := space N → (Fin (c.S.degree+1) → Plane) → ℂ

def weighted (V : Y.SeriesBundle Z c.S c.w c.J) (C D : Cutoff) (k : ℕ)
    (g : c.Gate) (q : c.Field) :=
  g q.2.1 q.2.2.1 * Y.freeInterpolation c.S c.w c.J V c.l C D k q

def raw (V : Y.SeriesBundle Z c.S c.w c.J) (C D : Cutoff) (k : ℕ)
    (g : c.Gate) (b : c.Field → ℝ) (q : c.Field) :=
  (b q:ℂ) * c.weighted V C D k g q

def sectionMask (g : c.Gate) (b : c.Field → ℝ) (v : ℝ × ℝ) : ℝ :=
  let y := c.axisSite v
  b (0,0,y) * (g 0 y.1).re

def sectionSymbol (x : space N) (V : Y.SeriesBundle Z c.S c.w c.J)
    (C D : Cutoff) (k : ℕ) (g : c.Gate) (b : c.Field → ℝ) : c.Symbol :=
  fun t y => c.raw V C D k g b (t.1,t.1 • t.2 • x,y)

lemma flat_action (h : c.Flat) (z : space N) (y : CycleSpace c.S.degree) :
    c.join.phaseAt z y = Y.slotPhase c.S c.w c.V c.J c.l z y := by
  unfold Flat at h
  simp only [Join.phaseAt,h,slotPhase]
  rfl

lemma frame_diff : ContDiff ℝ ∞ c.F := by
  change ContDiff ℝ ∞ (fun q : Variables c.S.degree =>
    ((fun i => c.V i + (q.1.1 i • c.A.entering i +
      q.2 i • perpendicular (c.A.entering i))),q.1.2))
  fun_prop

lemma axis_diff : ContDiff ℝ ∞ c.axisSite :=
  c.frame_diff.comp (show ContDiff ℝ ∞ (Longitudinal.axis c.S.degree) by
    unfold Longitudinal.axis; fun_prop)

structure Subordinate (U : c.Box) (V : Y.SeriesBundle Z c.S c.w c.J)
    (C D : Cutoff) (g : c.Gate) (b : c.Field → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  local_gate : ∀ q ∈ tsupport b, ContDiffAt ℝ ∞
    (fun q : c.Field => g q.2.1 q.2.2.1) q
  regular : ∀ q ∈ tsupport b, ∀ k, ContDiffAt ℝ ∞
    (Y.freeInterpolation c.S c.w c.J V c.l C D k) q
  box : ∀ (h : ℝ) (z : space N) u, (h,z,c.F u) ∈ tsupport b → u ∈ U.K
  spacing : ∀ v, (0,0,c.axisSite v) ∈ tsupport b → c.A.Spaced (fun _ => v.1)
  room : ∀ v, (0,0,c.axisSite v) ∈ tsupport b → c.Room (c.axisSite v)
  touch : ∀ v, (0,0,c.axisSite v) ∈ tsupport b → g 0 (c.axisSite v).1 ≠ 0 →
    c.Touch (c.axisSite v).1
  real : ∀ v, (0,0,c.axisSite v) ∈ tsupport b →
    ((g 0 (c.axisSite v).1).re:ℂ) = g 0 (c.axisSite v).1

namespace Subordinate
variable {c : Y.Center} {U : c.Box} {V : Y.SeriesBundle Z c.S c.w c.J}
    {g : c.Gate} {b : c.Field → ℝ} (A : c.Subordinate U V C D g b)
include A

lemma raw_diff (k : ℕ) : ContDiff ℝ ∞ (c.raw V C D k g b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport b
  · exact ((Complex.ofRealCLM.contDiff.comp A.smooth).contDiffAt).mul
      ((A.local_gate q hq).mul (A.regular q hq k))
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hq] with y hy
  rw [raw,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]

theorem symbol_smooth (x : space N) (k : ℕ) :
    c.Smooth U (c.sectionSymbol x V C D k g b) := by
  constructor
  · intro q _ v
    have h : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × Variables c.S.degree =>
        (y.1.1,y.1.1 • y.1.2 • x,c.F y.2)) :=
      contDiff_fst.fst.prodMk ((by fun_prop : ContDiff ℝ ∞
        (fun y : (ℝ × ℝ) × Variables c.S.degree => y.1.1 • y.1.2 • x)).prodMk
          (c.frame_diff.comp contDiff_snd))
    exact ((A.raw_diff k).comp h).contDiffAt
  intro q _
  apply closure_minimal _ U.compact.isClosed
  intro u hu
  refine A.box q.1 (q.1 • q.2 • x) u (subset_tsupport b ?_)
  intro hh
  exact hu (by simp [sectionSymbol,raw,hh])

end Subordinate
end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors

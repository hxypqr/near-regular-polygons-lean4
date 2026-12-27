import Polygon.OrbitMobileCover
import Polygon.OrbitSeamIntegral

/-! # Integrable densities and reflected chart sums -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Longitudinal CornerPlan Coherent.Moving Metric
open scoped Classical ContDiff
variable {n k r : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {x : space n} {U : ∀ c : Y.Center, c.Box}

namespace Seam

structure Disk (z : space n) (K : Body) (k : ℕ) (f : CycleSpace k → ℂ) where
  X : Fin (k+1) → Plane
  r : ℝ
  m : Fin (k+1) → Option (Fin n)
  charts : ∀ i, diskChart z K (X i) r (m i)
  support : ∀ v, f v ≠ 0 → ∀ i, v.1 i ∈ ball (X i) r

variable {K : Body} {z : space n} {f : CycleSpace k → ℂ}

def Disk.sum (D : Disk z K k f) (v : CycleSpace k) :=
  ∑ S ∈ (seams D.m).powerset, (physical K k).indicator (f ∘ reflect z D.m S) v

theorem Disk.exact_sum (D : Disk z K k f) (hf : Integrable f) :
    Integrable D.sum ∧ (∫ v, D.sum v) = ∫ v, f v := by
  have he (S) (_ : S ∈ (seams D.m).powerset) :
      Integrable ((physical K k).indicator (f ∘ reflect z D.m S)) :=
    (((preserving _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      hf).indicator measurable_physical
  refine ⟨integrable_finsetSum _ he,?_⟩
  unfold Disk.sum
  rw [integral_finsetSum _ he]
  simp_rw [integral_indicator measurable_physical]
  exact full_disk D.charts hf D.support

end Seam

namespace Mesh.Piece
variable (V : Y.Piece U x r)

def field (h s : ℝ) (v : CycleSpace V.c.S.degree) :=
  (√h:ℂ)⁻¹^V.c.J.card *
    (((↑(2*π*h):ℂ)^(V.c.S.degree+1))⁻¹ *
      (phase (V.c.join.phaseAt (h • s • x) v / h) * V.a (h,s) v))

theorem integral (h s : ℝ) : (∫ v, V.field h s v) = V.mass h s := by
  unfold field
  rw [integral_const_mul,integral_const_mul]
  rfl

theorem integrable :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, Integrable (V.field h s) := by
  let c := V.c
  let B := U c
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (half_pos B.pos)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) hv s hs
  have hq : (h,s) ∈ slab B.δ := slab_small B.pos ⟨⟨hh.le,hv⟩,hs⟩
  have hF : MeasurePreserving c.F := frame_preserving _ _ _
  have ha : Continuous (V.a (h,s) ∘ c.F) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact ((V.reg.1 _ hq v).comp v
      (show ContDiffAt ℝ ∞ (fun y => ((h,s),y)) v by fun_prop)).continuousAt
  have ht : HasCompactSupport (V.a (h,s) ∘ c.F) :=
    B.compact.of_isClosed_subset (isClosed_tsupport _) (V.reg.2 _ hq)
  have hi : Integrable (V.a (h,s)) :=
    (hF.integrable_comp_emb c.F.measurableEmbedding).mp (ha.integrable_of_hasCompactSupport ht)
  have he : Continuous (c.join.phaseAt (h • s • x)) := by
    unfold Join.phaseAt Beam.action
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [Beam.pathLength]
    by_cases hi : i ∈ c.A.cutsᶜ <;> simp only [hi,if_true,if_false,trail,cornerTime] <;> fun_prop
  have hp : Continuous (fun v => phase (c.join.phaseAt (h • s • x) v / h)) := by
    unfold phase
    fun_prop
  have hg : Integrable (fun v =>
      phase (c.join.phaseAt (h • s • x) v / h) * V.a (h,s) v) := by
    apply hi.norm.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with v
    change ‖phase (c.join.phaseAt (h • s • x) v / h) * V.a (h,s) v‖ ≤ ‖V.a (h,s) v‖
    rw [norm_mul,norm_phase,one_mul]
  exact (hg.const_mul _).const_mul _

end Mesh.Piece

end Polygon.Transfer.NormalForm.Sectors

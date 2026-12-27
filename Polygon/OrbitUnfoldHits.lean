import Polygon.OrbitStageTimed
import Polygon.OrbitUnfoldTimes
import Polygon.OrbitUnfoldTracked
import Polygon.OrbitUnfoldStitch

/-! # Only the support of the clocks needs to be identified -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff


namespace Scan
variable (U : Scan hn hR B) {E : Finset (Fin (U.Q.n+1))}
    {w₀ : U.grid.Y.SlotWord (U.grid.clock E)} (hw : included U.grid E w₀)
    {u : Fin ((U.grid.clock E).degree+1) → Beam.Image}

theorem narrow (hp : (U.full.spot E w₀ hw).Fixed r) (I : U.Labels hw u) :
    2 * (U.full.spot E w₀ hw).d < B.L ∧
      ∀ t, U.along hw I t ≠ 0 → |t| ≤ (U.full.spot E w₀ hw).d := by
  let p := U.full.spot E w₀ hw
  let m := U.full.side E w₀ hw
  have hm : Sheet p m := U.full.check E w₀ hw
  have hf : ∀ i, ¬ U.grid.Y.nearTip U.radius (w₀ i) := by
    rcases hw with h|h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    exact h.1
  have heq (t : ℝ) : I.clock U.grid.F rfl m t = weight m * U.along hw I t :=
    Clock.value p U.grid.F m I hf t
  have hpos : weight m ≠ 0 := by rw [weight_eq]; positivity
  have h₂ := (sheet_of p U.extended.1).1
  have h₃ : U.Q.t ≤ B.L := by
    conv_rhs => rw [← U.Q.duration]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) U.Q.pos.le)
  refine ⟨by linarith [U.Q.pos],fun t ht' => ?_⟩
  have hz : I.clock U.grid.F rfl m t ≠ 0 := by rw [heq]; exact mul_ne_zero hpos ht'
  exact Clock.bound p U.grid.F m I hz hm


variable (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
    (A : Mobile.Origins B U.grid.Y U.radius)

/-- Only support, with no comparison of the values or integrals. -/
def Hits (same : Fin k → Fin k → Prop) : Prop :=
  ∀ E, Isolated E → ∀ w (hw : included U.grid E w) (hp : (U.full.spot E w hw).Fixed r)
      (u) (I : U.Labels hw u), (∃ t, U.along hw I t ≠ 0) → ∃ i : Fin k,
    B.first i = B.first (index U.arms hp I) ∧ B.W i = B.W (index U.arms hp I) ∧
    (∀ j, same i j → Registry.Cluster B.L (U.full.spot E w hw).d
      (Mobile.clockWeight U.grid.F H A E w j)) ∧
    ∀ j, ¬ same i j → ∀ᵐ t ∂volume.restrict (Icc 0 B.L),
      Mobile.clockWeight U.grid.F H A E w j t = 0

theorem register {same : Fin k → Fin k → Prop} (hh : U.Hits H A same)
    (hm : ∀ E, Isolated E → ∀ w (hw : included U.grid E w), (U.full.spot E w hw).Fixed r →
      ∀ (u) (I : U.Labels hw u) (i : Fin k), Registry.Timed B.L (U.full.spot E w hw).d
        (Mobile.clockWeight U.grid.F H A E w i) (U.along hw I)) : U.Times H A same := by
  intro E he w hw hp u I
  obtain ⟨hd,hs⟩ := U.narrow hw hp I
  by_cases h : ∃ t, U.along hw I t ≠ 0
  · obtain ⟨i,hi,hi',hc,ho⟩ := hh E he w hw hp u I h
    exact ⟨i,hi,hi',fun j hj => Registry.stitch hd hs (hc j hj) (hm E he w hw hp u I j),ho⟩
  push Not at h
  have hz (j) : ∀ᵐ t ∂volume.restrict (Icc 0 B.L), Mobile.clockWeight U.grid.F H A E w j t = 0 := by
    obtain ⟨a,ha⟩ := hm E he w hw hp u I j
    filter_upwards [ha] with t ht
    exact by_contra fun hn => hn ((ht hn).2.1.trans (h _))
  refine ⟨index U.arms hp I,rfl,rfl,fun j _ => ⟨0,⟨le_rfl,B.pos.le⟩,?_⟩,fun j _ => hz j⟩
  filter_upwards [hz j] with t ht
  simp only [ht,h,zero_add]

end Scan
end Polygon.Transfer.NormalForm.Sectors.Unfold

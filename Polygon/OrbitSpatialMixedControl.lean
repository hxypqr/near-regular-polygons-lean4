import Polygon.OrbitRouteTipChoices
import Polygon.OrbitSpatialDirectWalls
import Polygon.OrbitWordParamConeSlotMixedPrepared

/-! # A common local tolerance for all mixed plans near one physical reference -/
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

open CornerPlan

def MixedControl (hn : 3 ≤ N) (hR : Regular N R) (e : Fin (k+1) → Fin N)
    (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane) (d : ℝ) :=
  Beam.MixedPrepared (beams e T X) (directSet e T X) d d ∧
    ∀ l ∈ sheets e T X, ∀ i, Sliding hn hR X (developments e l) i 1 1 →
      InteriorWall hn hR (developments e l) X i d

theorem Reference.mixed_control (h₅ : 5 ≤ N) (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X) :
    ∀ᶠ d in 𝓝 (0:ℝ), MixedControl hn hR e (elapsed P S) X d := by
  have ho : ∀ i ∈ directSet e (elapsed P S) X, (beams e (elapsed P S) X i).Ordinary := by
    intro i hi
    have ht (j : Fin (S.degree+1)) (v : Fin N) : X j ≠ point v 0 :=
      dist_pos.mp ((half_pos hr).trans_le ((h.1 j).2 v))
    exact ⟨ht _ _,ht _ _,elapsed_pos S i,(mem_directSet _ _ _ _).mp hi⟩
  obtain ⟨ρ,d,hρ,hd,hp⟩ := Beam.prepare_mixed h₅ (normal_data hn hR).self_of_nhds _ _ ho
  unfold MixedControl
  apply Eventually.and
  · filter_upwards [eventually_lt_nhds hρ,eventually_lt_nhds hd] with a ha hb
    exact hp.shrink ha.le hb.le
  rw [eventually_all_finset]
  intro l _
  apply eventually_all.mpr
  intro i
  by_cases hs : Sliding hn hR X (developments e l) i 1 1
  · obtain ⟨a,ha,hw⟩ := hs.interior
    exact (eventually_lt_nhds ha).mono fun _ hh _ => hw.shrink hh.le
  exact Eventually.of_forall fun _ he => (hs he).elim

end Polygon.Transfer.NormalForm.Sectors

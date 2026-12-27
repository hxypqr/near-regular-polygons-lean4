import Polygon.OrbitSpatialExactTruncate
import Polygon.OrbitSpatialExactWeighted

/-! # Arbitrary integrated accuracy from a finite expansion at each strict visit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

def truncationOrder {n : ℕ} (S : Window.Schedule n) (k : ℕ) :=
  k + (S.degree+1) + Fintype.card (Fin (S.degree+1))

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)

set_option maxHeartbeats 1200000 in
theorem truncated_estimate (h₅ : 5 ≤ N) (H : Surrounds D C)
    (x : space N) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (Y.imageField C D (domain hn hR x h s) h S w
        (Y.truncatedPath Z S w X J V l (truncationOrder S k) (h • s • x) h)) ∧
      ‖Y.mixedValue Z C D x S w X J l h s -
        Y.truncatedValue Z S w X J V l C D x (truncationOrder S k) h s‖ ≤ M*h^k := by
  let A := beams (Y.A.edge ∘ w) (elapsed P S) X
  let W := Y.slotApertures Z S
  obtain ⟨a,b,ha,hab,hb⟩ := bandpass_interval H
  have hb' := ha.le.trans hab
  choose E hE he using Y.truncated_error Z S w X J V l (truncationOrder S k) ha
  choose B hB hc using Beam.mixed_cost A J W
  obtain ⟨M,hM,hm⟩ := Beam.product_transfer (fun i => B i * (1+b)) E
    (fun i => mul_nonneg (hB i) (by positivity)) hE (k+(S.degree+1))
  obtain ⟨R,hR',hr⟩ := Y.image_transfer C D S w (k:=k) hM
  have hj : ∀ᶠ z in 𝓝 (0:space N), ∀ i, Tail.Fan.delta z (A i).edge < π/2 :=
    eventually_all.mpr (fun i => (delta_continuous hn (A i).edge).tendsto.eventually
      (eventually_lt_nhds (obtuse_zero h₅ (A i).edge)))
  refine ⟨R,hR',?_⟩
  filter_upwards [Cone.along_arc x (eventually_all.mpr he),Cone.along_arc x hj,
    Cone.along_arc x (normal_data hn hR),self_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h he' hj' hG (hh : 0 < h) hu s hs
  let z := h • s • x
  let K := domain hn hR x h s
  have G : Tail.Fan.NormalData K z := hG s hs
  have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨hh,hu⟩
  refine hr K z h hh (Y.partialPath Z S A J z h l) _
    (Y.partial_integrable Z S w A J C D G h l)
    (Y.image_measurable C D K h S w _ (Y.truncated_measurable Z S w X J V l _ _ _)) ?_
  intro v hv
  have hv' := Y.slot_support hv
  have hq (i) : |v.2 i| ∈ Icc a b := by
    have hi := hb _ _ (hv' i).2.2
    rw [abs_of_pos (ha.trans_le hi.1)]
    exact hi
  apply hm h hh'
  · intro i
    exact Beam.scale_cost (hB i) hh' (hq i).2
      (hc i G (hj' s hs i).le h (elapsed P S) l (v.1 (previous i)) (v.1 i) (v.2 i))
  · intro i
    exact he' s hs i G _ (hv' (previous i)).2.1 (hv' (previous i)).1 _ (hv' i).2.1
      (hv' i).1 h hh _ (hq i).1

theorem truncated_rate (h₅ : 5 ≤ N) (H : Surrounds D C) (x : space N)
    {q : ℝ} {k : ℕ} (hk : q ≤ k) :
    Rate q (fun h s => Y.mixedValue Z C D x S w X J l h s -
      Y.truncatedValue Z S w X J V l C D x (truncationOrder S k) h s) := by
  obtain ⟨M,_,he⟩ := Y.truncated_estimate Z S w X J V l h₅ H x k
  refine Rate.lower ⟨M,?_⟩ hk
  filter_upwards [he] with h hh s hs
  rw [Real.rpow_natCast]
  exact (hh s hs).2

end Mesh
end Polygon.Transfer.NormalForm.Sectors

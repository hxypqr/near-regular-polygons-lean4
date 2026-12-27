import Polygon.OrbitSpatialSignedRate

/-! # The full retarded integral of a direct slot decays to arbitrary order -/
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

open Cone.Slab.Slice
open scoped ContDiff

namespace Mesh
variable {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {Z : Slab} {x : space N} {s d : ℝ} {i : Fin (S.degree+1)}
    {X : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


theorem DirectSlot.rapid (H : Surrounds D C) (hw : w ∈ Y.surviving r Z S)
    (ht : Y.DirectSlot Z C D S w) (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w) := by
  obtain ⟨U,d,hd,hc,hb,⟨ha,hp⟩,hn'⟩ := ht
  let L := beams (Y.A.edge ∘ w) (elapsed P S) U
  let f (l : Fin (S.degree+1) → Beam.Image) (h s : ℝ) :=
    Y.imageIntegral C D (domain hn hR x h s) h S w
      (Y.reflected Z S L (h • s • x) h l)
  have he : ∀ l ∈ Beam.choices L, Rate q (f l) := by
    intro l hl
    obtain ⟨i,hi⟩ := ha l hl
    exact signed_image_rate H hc hw hd hb hi x q
  have hs := Rate.sum _ _ he
  obtain ⟨k,hk⟩ := exists_nat_gt q
  have hz : Rate (k:ℝ) (fun h s => Y.slotIntegral Z C D x h s S w -
      ∑ l ∈ Beam.choices L, f l h s) := by
    obtain ⟨M,_,hm⟩ := Y.slot_reflections Z S w L H (fun _ => rfl) hp hn' hc.covers x k
    refine ⟨M,?_⟩
    filter_upwards [hm] with h hh s h₀
    rw [Real.rpow_natCast]
    exact hh s h₀
  simpa only [sub_add_cancel] using (hz.lower hk.le).add hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors


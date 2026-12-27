import Polygon.OrbitEscapeDirect
import Polygon.OrbitEscapeRadial

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

/-! Uniform elimination of every nonstationary mixed branch in the
actual moving product. No assumption of strictness at any corner. -/
namespace Mobile
open Mesh CornerPlan
variable {e : Fin (S.degree+1) → Fin N}

set_option maxHeartbeats 1200000 in
theorem varying_rate (h₅ : 5 ≤ N) (ht : P.t + P.t < 1/2) (hr : 0 < r)
    (hx : Reference P r S e X) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → w ∈ Y.surviving r Z S → Y.Centered S w X d → Y.ShortPair Z d →
    ∀ {C D : Cutoff}, Surrounds D C → Mesh.InBand C D d →
    ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X, (plan _ _ _ hl).Located R →
    (plan _ _ _ hl).Varies R → ∀ x q,
      Rate q (F.signedValue C D S w X (directSet e (elapsed P S) X) l x) := by
  obtain ⟨a,ha,he⟩ := Escape.radial_control (r:=r) (S:=S) (e:=e) (X:=X) h₅ ht
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds,
    (hx.mixed_control h₅ hr).filter_mono nhdsWithin_le_nhds]
    with d (hd : 0 < d) hd' hm Y Z F w he' hw hc hs C D H hb l hl h₁ hv x q
  subst e
  rcases h₁.changes hr hx.1 hv with ⟨i,hi,hj,hc'⟩ | hr'
  · refine F.direct_rate (i:=i) H hc hw hd hb (hm.2 l hl i hc') ?_ ?_ x q
    · simpa only [CornerPlan.plan,Finset.mem_compl,not_not] using hi
    · simpa only [CornerPlan.plan,Finset.mem_compl,not_not] using hj
  exact he l hl h₁ hr' Y Z w rfl hw d hd hd' hc hs H hb x q F

end Mobile
end Polygon.Transfer.NormalForm.Sectors

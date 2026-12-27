import Polygon.OrbitEscapeSite
import Polygon.OrbitEscapeTick
import Polygon.OrbitWordParamConeRadialDiscard
import Polygon.OrbitHexWaveSommerfeldTwinDiscard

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

namespace Escape
open CornerPlan
variable {e : Fin (S.degree+1) → Fin N}
def Discardable (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (a : ℝ) :=
  ∀ (Y : Mesh P) (Z : Slab) (w : Y.SlotWord S), Y.A.edge ∘ w = e →
    w ∈ Y.surviving r Z S → ∀ d : ℝ, 0 < d → d ≤ a →
    Y.Centered S w X d → Y.ShortPair Z d → ∀ {C D : Cutoff}, Surrounds D C →
    Mesh.InBand C D d → ∀ (x : space N) (q : ℝ),
    ∀ F : Mobile Y Z, Rate q (F.signedValue C D S w X (directSet e (elapsed P S) X) l x)

def RadialControl (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane) (a : ℝ) :=
  ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
    (CornerPlan.plan e (elapsed P S) X hl).Located R →
    (CornerPlan.plan e (elapsed P S) X hl).RadialChange →
    Discardable P r S e X l a

lemma Discardable.mono {a : ℝ} (h : Discardable P r S e X l a) (hd : d ≤ a) :
    Discardable P r S e X l d :=
  fun Y Z w he hw b hb hl => h Y Z w he hw b hb (hl.trans hd)

theorem common_control
    (h : ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
      (CornerPlan.plan e (elapsed P S) X hl).Located R →
      (CornerPlan.plan e (elapsed P S) X hl).RadialChange →
      ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a) :
    ∃ a : ℝ, 0 < a ∧ RadialControl P r S e X a := by
  have he : ∀ᶠ a in 𝓝 (0:ℝ), RadialControl P r S e X a := by
    suffices ht : ∀ᶠ a in 𝓝 (0:ℝ), ∀ u : ↥(sheets e (elapsed P S) X),
        (CornerPlan.plan e (elapsed P S) X u.property).Located R →
        (CornerPlan.plan e (elapsed P S) X u.property).RadialChange →
        Discardable P r S e X u.val a from ht.mono fun _ ha l hl => ha ⟨l,hl⟩
    apply eventually_all.mpr
    rintro ⟨l,hl⟩
    by_cases hh : (CornerPlan.plan e (elapsed P S) X hl).Located R ∧
        (CornerPlan.plan e (elapsed P S) X hl).RadialChange
    · obtain ⟨b,hb,hu⟩ := h l hl hh.1 hh.2
      exact (eventually_lt_nhds hb).mono fun _ hd _ _ => hu.mono hd.le
    exact Eventually.of_forall fun _ h₁ h₂ => (hh ⟨h₁,h₂⟩).elim
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists


end Escape
namespace Escape
open CornerPlan
variable {e : Fin (S.degree+1) → Fin N}
set_option maxHeartbeats 800000
theorem discard_before (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X) (h : (plan _ _ _ hl).Located R)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∉ (plan _ _ _ hl).cuts)
    (hv : 0 < (plan _ _ _ hl).radialSlope i (tip (e i+1))) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  let A := beams e (elapsed P S) X i
  let B := beams e (elapsed P S) X (i+1)
  have hu := (plan _ _ _ hl).corner i hi
  have hi' : i ∉ directSet e (elapsed P S) X := Finset.mem_compl.mp hi
  have hj' : i+1 ∈ directSet e (elapsed P S) X :=
    not_not.mp (Finset.mem_compl.not.mp hj)
  have hT : elapsed P S i < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hdist : dist (X i) (tip (e i+1)) < 1/2 :=
    (le_add_of_nonneg_left dist_nonneg).trans_lt (hu.trans_lt hT)
  have hb := h.ne_after i
  rw [after,if_neg hj] at hb
  rw [radialSlope,before,after,if_pos hi,if_neg hj] at hv
  obtain ⟨a,ha,hpass⟩ := Beam.corner_before (A:=A) (B:=B) (u:=l (i+1))
    h₅ hn hR (h.off _ _) (h.off _ _) hb hu hv
  obtain ⟨ε,δ,_,hε,hδ,hδ',_,hp⟩ :=
    radial_local h₅ hn hR (dist_pos.mpr (h.off i _)) hdist ha
  refine ⟨δ,hδ,?_⟩
  intro Y Z w he hw d hd hd' hc hs C D H hh x q F
  subst e
  have hn' := hs.narrow le_rfl S w X
  refine F.site_rate (i:=i) H hc hw hd hh ?_ x q
  intro g hg hsup
  have hh' := hpass d ε δ (hd'.trans (hδ'.trans hε)) hε hδ (hδ'.trans hε)
    (Y.slotApertures Z S i) (Y.slotApertures Z S (i+1))
    (hn' i).1 (hn' i).2 g hg
    (IsCompact.of_isClosed_subset (Y.fine.smooth.support (w i)) (isClosed_tsupport g)
      (closure_minimal hsup (isClosed_tsupport _)))
  refine Mobile.tick_decay hc hw hp hd' hδ le_rfl hg hsup ?_
  rw [Mesh.siteKernel_actual hi',Mesh.siteKernel_signed hj']
  exact hh'

theorem discard_after (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X) (h : (plan _ _ _ hl).Located R)
    (hi : i ∉ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts)
    (hv : 0 < (plan _ _ _ hl).radialSlope i (tip (e (i+1)+1))) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  let A := beams e (elapsed P S) X i
  let B := beams e (elapsed P S) X (i+1)
  have hu := (plan _ _ _ hl).corner (i+1) hj
  rw [previous_next] at hu
  have hj' : i+1 ∉ directSet e (elapsed P S) X := Finset.mem_compl.mp hj
  have hi' : i ∈ directSet e (elapsed P S) X :=
    not_not.mp (Finset.mem_compl.not.mp hi)
  have hT : elapsed P S (i+1) < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hdist : dist (X i) (tip (e (i+1)+1)) < 1/2 :=
    (le_add_of_nonneg_right dist_nonneg).trans_lt (hu.trans_lt hT)
  have hb := h.ne_before i
  rw [before,if_neg hi,developments,List.reverse_reverse] at hb
  rw [radialSlope,before,after,if_neg hi,if_pos hj,developments,List.reverse_reverse] at hv
  obtain ⟨a,ha,hpass⟩ := Beam.corner_after (A:=A) (B:=B) (u:=l i)
    h₅ hn hR (h.off _ _) (h.off _ _) hb hu hv
  obtain ⟨ε,δ,_,hε,hδ,hδ',_,hp⟩ :=
    radial_local h₅ hn hR (dist_pos.mpr (h.off i _)) hdist ha
  refine ⟨δ,hδ,?_⟩
  intro Y Z w he hw d hd hd' hc hs C D H hh x q F
  subst e
  have hn' := hs.narrow le_rfl S w X
  refine F.site_rate (i:=i) H hc hw hd hh ?_ x q
  intro g hg hsup
  have hh' := hpass d ε δ (hd'.trans (hδ'.trans hε)) hε hδ (hδ'.trans hε)
    (Y.slotApertures Z S i) (Y.slotApertures Z S (i+1))
    (hn' (i+1)).1 (hn' (i+1)).2 g hg
    (IsCompact.of_isClosed_subset (Y.fine.smooth.support (w i)) (isClosed_tsupport g)
      (closure_minimal hsup (isClosed_tsupport _)))
  refine Mobile.tick_decay hc hw hp hd' hδ le_rfl hg hsup ?_
  rw [Mesh.siteKernel_signed hi',Mesh.siteKernel_actual hj']
  exact hh'

theorem discard_twins (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X)
    (hc : (plan _ _ _ hl).Located R)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  have hT (j : Fin (S.degree+1)) : elapsed P S j < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hg := CornerPlan.twin_gate h₅ hn hR hc.off hT
    (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj)
  obtain ⟨a,ha,hf⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (hg.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ε,δ,hδ,hb',hp,he⟩ := hf
  refine ⟨a,ha,?_⟩
  intro Y Z w h hw d hd hda hC hS C D H hband x q F
  subst e
  have hN := hS.narrow hda S w X
  have hA : Y.Centered S w X a :=
    fun U hU => closedBall_subset_closedBall hda (hC U hU)
  refine F.site_rate (i:=i) H hA hw ha (hband.mono hda) ?_ x q
  intro g hg hsup
  have hh := he _ _ (hN i).1 (hN i).2 (hN (i+1)).1 (hN (i+1)).2
    g hg (IsCompact.of_isClosed_subset (Y.fine.smooth.support (w i)) (isClosed_tsupport g)
      (closure_minimal hsup (isClosed_tsupport _)))
  have heq := (plan _ _ _ hl).adjacent_elapsed ht hi hj
  have hu : i ∉ directSet (Y.A.edge ∘ w) (elapsed P S) X := Finset.mem_compl.mp hi
  have hv : i+1 ∉ directSet (Y.A.edge ∘ w) (elapsed P S) X := Finset.mem_compl.mp hj
  refine Mobile.tick_decay hA hw hp hb' hδ le_rfl hg hsup ?_
  rw [Mesh.siteKernel_actual hu,Mesh.siteKernel_actual hv]
  exact hh.tick heq

theorem radial_control (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2) :
    ∃ a : ℝ, 0 < a ∧ RadialControl P r S e X a := by
  apply common_control
  intro l hl hc hv
  obtain ⟨i,hi⟩ := hv
  let G := CornerPlan.plan _ _ _ hl
  rcases hi with ⟨hi,hd⟩ | ⟨hj,hd⟩
  · by_cases hj : i+1 ∈ G.cuts
    · exact discard_twins h₅ ht hl hc hi hj
    exact discard_before h₅ ht hl hc hi hj hd
  · by_cases hi : i ∈ G.cuts
    · exact discard_twins h₅ ht hl hc hi hj
    exact discard_after h₅ ht hl hc hi hj hd


end Escape
end Polygon.Transfer.NormalForm.Sectors

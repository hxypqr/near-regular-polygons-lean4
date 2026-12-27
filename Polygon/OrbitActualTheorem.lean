import Polygon.OrbitActualSmooth

/-! The actual local trace has a cyclic oscillatory expansion with compact smooth
amplitudes independent of direction and of the requested error power. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable (F : Mobile Y Z)

open CornerPlan

variable {r : ℝ}


omit [NeZero N] in
lemma scaled_path {Q : ℝ × space N → Prop} (x : space N) (hq : ∀ᶠ t in 𝓝 (0,0), Q t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, Q (h,h • s • x) := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hq
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu, Cone.along_arc x
    (show ∀ᶠ z in 𝓝 (0:space N), z ∈ v from hv)] with t ht hs s h'
  exact h (show (t,t • s • x) ∈ u ×ˢ v from ⟨ht,hs s h'⟩)

set_option maxHeartbeats 1200000 in
theorem smooth_cycles (h₅ : 5 ≤ N) {r : ℝ} (hr : 0 < r)
    {e : Fin (S.degree+1) → Fin N} (hX : Reference P r S e X) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → Y.Centered S w X d → Y.ShortPair Z d →
    ∀ hs : ∀ i, i ∉ J → Y.Shielded Z S w i,
    ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff} (hc : Away C)
      (H : Surrounds D C),
    ∃ B : (Fin (S.degree+1) → Beam.Image) → ℕ → AmbientPhase N S.degree → ℂ,
      (∀ l ∈ sheets e (elapsed P S) X,
        (∀ k, ContDiff ℝ ∞ (B l k)) ∧
        (∃ K, IsCompact K ∧ ∀ k, tsupport (B l k) ⊆ K) ∧
        (∀ v ∈ F.cluster C D S w, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v),
          ∀ k, B l k y = F.interpolation S w J (openBundle hs) l C D k y) ∧
        (∀ v, F.amplitude C D S w (body hn hR 0) 0 v ≠ 0 → ∀ k,
          B l k (0,0,v) = (F.G.layout 0).spatialWeight w v.1 * slotFrequency S C D v.2 *
            Y.zeroProduct Z S w J l 0 v)) ∧
      ∀ (x : space N) (q : ℝ) (k : ℕ), q ≤ k →
      Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
        ∑ l ∈ sheets e (elapsed P S) X,
          physicalMass S.degree J.card (Y.slotPhase S w X J l (h • s • x))
            (localized S (domain hn hR x h s) (B l (truncationOrder S k)) (h • s • x) h) h) := by
  intro J
  filter_upwards [(hX.mixed_control h₅ hr).filter_mono nhdsWithin_le_nhds,
      (eventually_le_nhds (show 0 < P.t/8 from div_pos P.pos (by norm_num))).filter_mono
        nhdsWithin_le_nhds]
    with d he hd Y Z F w he' hx hshort hs ι b C D hc H
  subst e
  let V := openBundle hs
  let L := sheets (Y.A.edge ∘ w) (elapsed P S) X
  choose! B hB hk heg hEq using fun l (hl : l ∈ L) =>
    F.smooth_model h₅ hr hX hl hd hx V (openBundle_open hs) hc H
  refine ⟨B,?_,?_⟩
  · intro l hl
    refine ⟨hB l hl,hk l hl,heg l hl,?_⟩
    intro v hv k
    have hv' : v ∈ F.cluster C D S w := subset_tsupport
      (fun q : space N × CycleSpace S.degree =>
        F.amplitude C D S w (body hn hR q.1) q.1 q.2) (a:=(0,v)) hv
    exact ((heg l hl v hv').self_of_nhds k).trans
      (F.active_smooth_zero h₅ hr hX hl hd hx V hc H.away k hv).2
  intro x q k hq
  have h := F.cyclic_expansion h₅ b hc H hx he.1 (hshort.narrow le_rfl S w X) V x q hq
  simp_rw [cyclic_mass] at h
  obtain ⟨A,hA⟩ := h
  have hu : ∀ᶠ z in 𝓝 (0:space N), ∀ l ∈ L, ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ (C D : Cutoff) (k : ℕ) (h : ℝ), 0 < h →
        F.filled S w J V l C D K k z h = F.symbol S w J V l C D K k z h :=
    (eventually_all_finset L).mpr fun _ hl => F.filled_eq h₅ hr hX hl hd hx V
  refine ⟨A,?_⟩
  filter_upwards [hA,Cone.along_arc x hu,Cone.along_arc x (normal_data hn hR),
    scaled_path x ((eventually_all_finset L).mpr hEq),self_mem_nhdsWithin]
    with h ha hU hG hE (hh : 0 < h) s hs'
  convert ha s hs' using 3
  apply Finset.sum_congr rfl
  intro l hl
  exact congrArg (fun a => physicalMass S.degree J.card
    (Y.slotPhase S w X J l (h • s • x)) a h) ((hE s hs' l hl (truncationOrder S k)).symm.trans
      (hU s hs' l hl (hG s hs') C D _ h hh))

end Polygon.Transfer.NormalForm.Sectors.Mobile

import Polygon.OrbitActualCanonical

/-! Every shielded pair admits one classical table smooth on a whole neighborhood
of the limiting two-mask box. Its coefficients are independent of the table. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open CornerPlan Metric
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable {i : Fin (S.degree+1)} {p : ℝ} {x y : Plane}


lemma VertexSeries.canonical_eq (V : Y.VertexSeries Z S w i)
    {v : SceneDomain N} (hv : v ∈ Y.vertexBox S w i V.a) (k : ℕ) :
    (Y.slotApertures Z S i).canonical (wallReading (Y.A.edge (w i))) k v = V.A k v := by
  let W := Y.slotApertures Z S i
  let e := Y.A.edge (w i)
  have hd : Develops (fun q => W.exactAmplitude (wallReading e) 1 q 0 v)
      (fun j => V.A j v) := by
    intro j
    obtain ⟨M,hM,he⟩ := V.error j
    refine ⟨M,hM,?_⟩
    intro q hq
    have hl : arrival (wallReading e) v = cornerTime v.1 e v.2.1 v.2.2 := siteScene_length v
    have hh := he v hv 1 q 0 (by positivity)
    change |q/1|^(j+1) * ‖wallError W e V.A j 1 q 0 v‖ ≤ M at hh
    rw [wallError,wallReading_exact hv.2] at hh
    simpa only [exactAmplitude,hl,div_one,abs_of_pos hq] using hh
  exact congrFun hd.extracted_eq k

def VertexSeries.OpenTable (V : Y.VertexSeries Z S w i) : Prop :=
  ∀ u ∈ closure (Y.vertexBox S w i V.a), ∀ᶠ v in 𝓝 u,
    ∀ k, ContDiffAt ℝ ∞ (V.A k) v

theorem Shielded.open_table (H : Y.Shielded Z S w i) :
    ∃ V : Y.VertexSeries Z S w i, V.OpenTable := by
  obtain ⟨B⟩ := H.series
  obtain ⟨d,V,hw,hv,he⟩ := H
  let W := Y.slotApertures Z S i
  let e := Y.A.edge (w i)
  let X := Y.A.supports (w (previous i))
  let U := Y.A.supports (w i)
  have hX : IsCompact X := (Y.fine.smooth.support _).isCompact
  have hU : IsCompact U := (Y.fine.smooth.support _).isCompact
  obtain ⟨a,ha,hp,_⟩ := supportBox_legal (i:=e) hn hX hU hv he
  have ht : interior {z : space N | ∀ x y, ContDiffAt ℝ ∞ (siteScene e) (z,x,y)} ∈ 𝓝 (0:space N) :=
    interior_mem_nhds.mpr (siteScene_smooth hn e)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  let b := min (min a r) B.a
  have hb : 0 < b := lt_min (lt_min ha hr) B.pos
  have hsub (t) (ht : b ≤ t) : supportBox e X U b ⊆ supportBox e X U t := fun _ hu =>
    ⟨⟨closedBall_subset_closedBall ht hu.1.1,hu.1.2⟩,hu.2⟩
  have hp' (j) : MapsTo (wallReading e j) (closure (supportBox e X U b)) (V j) :=
    fun _ hu => hp j (closure_mono (hsub a ((min_le_left _ _).trans (min_le_left _ _))) hu)
  have hs' := wallReading_open (i:=e) (a:=b) hX hU hv
    ((closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right a r))).trans hs) hp'
  let A := W.canonical (wallReading e)
  have hl : ∀ u ∈ closure (supportBox e X U b), ∀ᶠ v in 𝓝 u,
      ∀ k, ContDiffAt ℝ ∞ (A k) v :=
    fun u hu => canonical_near hv hw (fun j => hp' j hu) (hs' u hu) (fun _ => rfl)
  have hc := supportBox_compact (i:=e) (a:=b) hX hU
  have hB := hsub B.a (min_le_right _ _)
  have hf (k : ℕ) (u) (hu : u ∈ supportBox e X U b) : A k u = B.A k u :=
    B.canonical_eq (hB hu) k
  refine ⟨⟨b,A,hb,fun k => Jet.fixed hc (fun u hu => (hl u hu).self_of_nhds k),
    fun u hu => (hf 0 u hu).trans (B.initial u (hB hu)),?_⟩,hl⟩
  intro k
  obtain ⟨M,hM,hm⟩ := B.error k
  refine ⟨M,hM,?_⟩
  intro v hv h p t hp
  unfold wallError
  simp only [hf _ v hv]
  exact hm v (hB hv) h p t hp

def openBundle (H : ∀ i, i ∉ J → Y.Shielded Z S w i) : Y.SeriesBundle Z S w J :=
  fun i hi => (H i hi).open_table.choose

lemma openBundle_open (H : ∀ i, i ∉ J → Y.Shielded Z S w i) (i) (hi : i ∉ J) :
    (openBundle H i hi).OpenTable := (H i hi).open_table.choose_spec

end Polygon.Transfer.NormalForm.Sectors.Mesh

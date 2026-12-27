import Polygon.OrbitSpatialWaveDisk

/-! # Compatibility of the local odd realizations on overlaps -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {x y p : Plane}
    {l r : ℝ} {i j : Option (Fin n)} {f : Ambient}

lemma diskChart.label (H : Arena z K) (hi : diskChart z K x l i)
    {e : Fin n} (hp : p ∈ edge z e) (hx : p ∈ ball x l) : i = some e := by
  cases i with
  | none => exact ((H.edge_mem hp).2 (hi hx)).elim
  | some i =>
    obtain ⟨_,_,_,hh⟩ := hi
    have he := ((hh p hx).2.2.2 (H.edge_mem hp)).1
    exact congrArg some (Classical.byContradiction fun h => (H.hit_strict h he).ne (H.hit_eq hp))

theorem diskChart.overlap (H : Arena z K) (hi : diskChart z K x l i)
    (hj : diskChart z K y r j) (hp : p ∈ K.pts)
    (hx : p ∈ ball x l) (hy : p ∈ ball y r) (hne : i ≠ j) :
    ball x l ∩ ball y r ⊆ K.pts := by
  intro u hu
  cases i with
  | none => exact interior_subset (hi hu.1)
  | some i =>
    obtain ⟨_,_,_,hh⟩ := hi
    by_contra h
    have hl : face z i p ≤ 1 := (H.inside p).mp hp i
    have hr : 1 < face z i u := lt_of_not_ge fun h' => h ((hh u hu.1).1.mpr h')
    have hs := ((convex_ball x l).inter (convex_ball y r)).isPreconnected
    obtain ⟨v,hv,hv'⟩ := hs.intermediate_value (a:=p) ⟨hx,hy⟩ hu
      (face z i).continuous_of_finiteDimensional.continuousOn (show 1 ∈ Icc _ _ from ⟨hl,hr.le⟩)
    obtain ⟨hk,hk',_,ht⟩ := hh v hv.1
    have he := (ht ⟨subset_closure (hk.mpr hv'.le),fun h' => hv'.not_lt (hk'.mp h')⟩).1
    exact hne (hj.label H he hv.2).symm

lemma diskChart.fold_supported (H : Arena z K) (hi : diskChart z K x l i)
    (hf : ∀ᵐ u ∂volume, f u ≠ 0 → u ∈ K.pts) :
    fold (room K) z i f = (restrictWave K f).val := by
  cases i with
  | none => exact (projected_room K f).symm
  | some i =>
    let e := Path.mirrorIso z i
    obtain ⟨p,hp,_,_⟩ := hi
    apply Lp.ext
    filter_upwards [(room K).oddPart_ae e f,projected_ae K f,
      (Region.preserving e).quasiMeasurePreserving.ae hf] with u h₁ h₂ h₃
    change (room K).oddPart e f u = ((closed K).orthogonalProjectionOnto f).val u
    rw [h₁,h₂]
    change (interior K.pts).indicator (fun v => f v - f (e v)) u = _
    by_cases hu : u ∈ interior K.pts
    · have hz : f (e u) = 0 := by
        by_contra h
        have ha := (H.inside _).mp (h₃ h) i
        change face z i (reflectSide i z u) ≤ 1 at ha
        rw [H.mirror_face hp] at ha
        linarith [(H.strict _).mp hu i]
      rw [if_pos hu,indicator_of_mem hu,hz,sub_zero]
    rw [if_neg hu,indicator_of_notMem hu]

theorem fold_overlap (H : Arena z K) (hi : diskChart z K x l i)
    (hj : diskChart z K y r j) (hp : p ∈ K.pts)
    (hx : p ∈ ball x l) (hy : p ∈ ball y r)
    (hf : ∀ᵐ u ∂volume, f u ≠ 0 → u ∈ ball x l ∩ ball y r) :
    fold (room K) z i f = fold (room K) z j f := by
  by_cases he : i = j
  · rw [he]
  have hg : ∀ᵐ u ∂volume, f u ≠ 0 → u ∈ K.pts :=
    hf.mono fun _ h h' => hi.overlap H hj hp hx hy he (h h')
  rw [hi.fold_supported H hg,hj.fold_supported H hg]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving


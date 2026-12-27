import Polygon.OrbitHexWindowExactRegroup

/-! # A local image estimate and an unsigned coverage identity suffice -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

namespace HexModels
variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {H : HexModels Y r Z σ η U} {hc : Away C}

def Coverage (H : HexModels Y r Z σ η U)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (d : ∀ E, Y.SheetTimes (F E)) :=
  let L := baseLength (trials j)
  ∃ (b : CornerCutoff 6 r) (X : Fin 48 → ℝ → Fin (P.n+1) → Plane),
    ∀ i, ContinuousOn (X i) (Icc 0 L) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 L), Clear 6 r (X i t)) ∧
      ∀ E, Isolated E →
        H.totalTime (F E) (d E) i = ∫ t in Icc 0 L, b.exterior E (X i t)

theorem Coverage.multiplicity {d : ∀ E, Y.SheetTimes (F E)}
    (hd : H.Coverage F d) (i : Fin 48) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset,
      (-1:ℝ)^(S \ E).card * H.totalTime (F E) (d E) i = baseLength (trials j) := by
  obtain ⟨b,X,hX⟩ := hd
  exact b.signed_mass (Hexagon.Physical.family (trials_pos j)).pos
    (hX i).1 (hX i).2.1 _ (hX i).2.2

def LocalComparison (H : HexModels Y r Z σ η U)
    (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (D : Cutoff) (x : space 6) : Prop :=
  ∃ (d : ∀ E, Y.SheetTimes (F E)) (k : ℕ), target 3 ≤ k ∧ H.Coverage F d ∧
    ∀ E, Isolated E → H.ImageRates (F E) (d E) hc D x k

theorem LocalComparison.truncated (hv : ThreeVisits Y r Z σ η U)
    (hl : H.LocalComparison F hc D x) :
    Y.TruncatedComparison (Hexagon.Physical.family (trials_pos j)) r F Z σ η U hc D x := by
  let M := Hexagon.Physical.family (trials_pos j)
  obtain ⟨d,k,hk,hd,he⟩ := hl
  let a := fun E => H.totalTime (F E) (d E)
  let f E h s := ∑ w ∈ Y.tipSlots r Z σ η (F E),
    Y.truncatedLeading 3 U Z (adjusted M hc) D x (F E) w k h s
  let g E h s := ∑ i, a E i • hexDensity j C x i h s
  have hh : Rate (target 3) (fun h s =>
      (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * f E h s) -
      ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card * g E h s) := by
    simp_rw [←Finset.sum_sub_distrib,←mul_sub]
    exact Rate.sum _ _ fun S hS => Rate.sum _ _ fun E hE => constant_rate
      ((he E (CornerCutoff.erased_isolated hS hE)).schedule hv) _
  obtain ⟨A,hA⟩ := hh
  refine ⟨k,hk,A,?_⟩
  filter_upwards [hA] with h ht s hs
  have he' := ht s hs
  unfold g at he'
  rw [signed_densities a hd.multiplicity (fun i => hexDensity j C x i h s)] at he'
  exact he'

end HexModels
end Polygon.Transfer.NormalForm.Sectors


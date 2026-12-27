import Polygon.OrbitHexWaveSommerfeldTemporalSites

/-! Spatial measurability of the restricted sum-of-durations window. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N n : ℕ} [NeZero N] {a : ℝ}
variable {A : Layout N} {p : space N}

lemma localizedTime_meas (W : Slab) (hc : Away C) (hd : Away D)
    {δ : Fin (n+1) → ℝ} (hδ : ∀ i, δ i ∈ Ioo 0 π)
    {Ω : Type} [MeasurableSpace Ω] {x y : Ω → Fin (n+1) → Plane}
    (hx : ∀ i, Measurable (fun z => x z i)) (hy : ∀ i, Measurable (fun z => y z i))
    (h t : ℝ) :
    Measurable (fun z => localizedTime hc hd W δ (x z) (y z) h t) := by
  let F (z : Ω × (Fin (n+1) → ℝ)) :=
    ∏ i, Temporal.response W (cut_away hc hd i) (δ i) (x z.1 i) (y z.1 i) h t (z.2 i)
  have hp (i : Fin (n+1)) : Measurable (fun U : Fin (n+1) → ℝ => U i) := measurable_pi_apply _
  have hm : Measurable F := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    exact response_meas W (cut_away hc hd i) (hδ i) ((hx i).comp measurable_fst)
      ((hy i).comp measurable_fst) ((hp i).comp measurable_snd) h t
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (tube (Fin (n+1)) h t))).measurable

theorem Layout.transient_meas (S : A.Smooth) (H : A.safe p a)
    (K : Body) (W : Slab) (hc : Away C) (hd : Away D)
    (h t : ℝ) (w : Fin (n+1) → Fin A.count) :
    Measurable (A.transient K p W hc hd h t w) := by
  have hu : MeasurableSet (univ.pi (fun _ : Fin (n+1) => interior K.pts)) :=
    MeasurableSet.univ_pi fun _ => isOpen_interior.measurableSet
  have hx (i : Fin (n+1)) : Measurable (fun X : Fin (n+1) → Plane => X i) := measurable_pi_apply _
  have hm : Measurable (A.spatialWeight w) := Finset.measurable_prod _
    (fun i _ => (S.smooth _).continuous.measurable.comp (hx i))
  exact (hm.indicator hu).mul (localizedTime_meas W hc hd
    (δ:=fun i => Tail.Fan.delta p (A.edge (w i))) (fun i => (H _).1)
    (x:=fun (X : Fin (n+1) → Plane) i => centerFrame p (A.edge (w i)) (X (previous i)))
    (y:=fun (X : Fin (n+1) → Plane) i => centerFrame p (A.edge (w i)) (X i))
    (fun i => (center_preserving p _).measurable.comp (hx _))
    (fun i => (center_preserving p _).measurable.comp (hx _)) h t)

end Polygon.Transfer.NormalForm.Sectors

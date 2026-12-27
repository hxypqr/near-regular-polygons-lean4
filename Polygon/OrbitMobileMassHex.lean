import Polygon.OrbitMobileMassIntegral
import Polygon.OrbitHexWindowExactMoving

/-! # Preservation of all 48 orbit masses for moving even masks -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical ContDiff
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)} {x z : space 6} {k : ℕ}

namespace HexSamples
variable (A : HexSamples P r F) (B : Mobile Y Z)

def mobileWeights (z : space 6) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E))
    (i : Fin 48) (t : ℝ) :=
  B.registered A.ordered r z E w (HexCurve.sample P (A.route i) t)

def mobileMass (z : space 6) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E))
    (i : Fin 48) :=
  ∫ t in Icc 0 (baseLength (trials j)), A.mobileWeights B z E w i t

theorem mobileWeights_eq (z : space 6) (hE : Isolated E) (w : Y.SlotWord (F E))
    (i : Fin 48) (t : ℝ) :
    A.mobileWeights B z E w i t = B.gateProduct r z (A.sites hE i t) w := by
  unfold mobileWeights Mobile.registered
  rw [dif_pos hE]
  rfl

theorem mobileMass_zero (z : space 6) (hw : ¬ ∀ l, ¬Y.nearTip r (w l)) (i : Fin 48) :
    A.mobileMass B z E w i = 0 := by
  push Not at hw
  obtain ⟨l,hl⟩ := hw
  have he t : A.mobileWeights B z E w i t = 0 := by
    unfold mobileWeights Mobile.registered
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ l)
      exact if_pos hl
    exact rfl
  simp [mobileMass,he]

theorem mobile_schedule (z : space 6) (hE : Isolated E) (i : Fin 48) (t : ℝ) :
    ∑ w : Y.SlotWord (F E), A.mobileWeights B z E w i t =
      ∏ l ∈ Finset.univ \ E, B.far r z (HexCurve.sample P (A.route i) t l) :=
  B.registered_sum A.ordered r z hE _

theorem mobile_basepoint (hP : P.t < 1) (hz : B.Ready z) (i : Fin 48)
    (t : ℝ) (ht : t ∈ Icc 0 (baseLength (trials j))) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), A.mobileWeights B z E w i t = 1 :=
  B.registered_signed A.ordered hz ((HexCurve.sampled P (A.physical i).chain hP).2.1 t ht)
    (A.clear i t ht)

theorem mobile_multiplicity (hP : P.t < 1) (hz : B.Ready z) (i : Fin 48) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), A.mobileMass B z E w i = baseLength (trials j) := by
  have hh := HexCurve.sampled P (A.physical i).chain hP
  exact B.signed_integral A.ordered hz (A.physical i).chain.pos.le hh.1.continuousOn
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ⟨hh.2.1 t ht,A.clear i t ht⟩)

theorem placed_multiplicity (hP : P.t < 1) (hε : 4 * Y.ε ≤ r)
    (hz : B.Ready z) (i : Fin 48) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∑ w : Y.SlotWord (F E), A.mass (B.place z hz) E w i = baseLength (trials j) :=
  A.multiplicity (Y:=B.place z hz) hP hε i

theorem mobile_densities (hP : P.t < 1) (hz : B.Ready z) (f : Fin 48 → ℂ) :
    (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
      ∑ i, (∑ w, A.mobileMass B z E w i) • f i) =
      ∑ i, baseLength (trials j) • f i :=
  signed_densities (fun E i => ∑ w, A.mobileMass B z E w i) (A.mobile_multiplicity B hP hz) f

theorem mobile_phase (hP : P.t < 1) (C : Cutoff) (x : space 6) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
      ∑ i, (∑ w, A.mobileMass B (h • s • x) E w i) • hexDensity j C x i h s) =
      ∑ i, baseLength (trials j) • hexDensity j C x i h s := by
  filter_upwards [B.ready_ray x] with h hh s hs
  exact A.mobile_densities B hP (hh s hs) (fun i => hexDensity j C x i h s)

end HexSamples
end Polygon.Transfer.NormalForm.Sectors

import Polygon.OrbitSpatialCompactPairs
import Polygon.OrbitSpatialWeightedSteps
import Polygon.OrbitSpatialRepresentative

/-! # A common neighborhood on a positive frequency band for each direct development -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {a b y d : Plane} {p q : ℝ}


def RapidSite (w : Fin (k+1) → List (Fin n)) (X : Fin (k+1) → Plane) (a b : ℝ) :=
  ∃ (i : Fin (k+1)) (d : ℝ) (U : Set Foci), 0 < d ∧ IsOpen U ∧
    (∀ p ∈ Icc a b, ∀ q ∈ Icc a b, focusTriple w X i p q ∈ U) ∧
    PairDecay (X i) d U

theorem HasVariation.site {K : Body} {w : Fin (k+1) → List (Fin n)}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    (hv : HasVariation K X w) (hw : timedChoice e X T w) (ht : ∀ i, 0 < T i)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : RapidSite w X a b := by
  obtain ⟨i,hi⟩ := hv.positive hw ht
  let K' := (Icc a b) ×ˢ (Icc a b)
  let f := fun z : ℝ × ℝ => focusTriple w X i z.1 z.2
  have hf : Continuous f := by unfold f focusTriple; fun_prop
  have hh : IsCompact (f '' K') := (isCompact_Icc.prod isCompact_Icc).image hf

  have hx : ∀ z ∈ f '' K', z.1 = X i := by
    rintro _ ⟨u,_,rfl⟩
    rfl
  have hg : ∀ z ∈ f '' K', ∃ v, Good v z := by
    rintro _ ⟨u,hu,rfl⟩
    exact hi u.1 u.2 (ha.trans_le hu.1.1) (ha.trans_le hu.2.1)
  obtain ⟨d,hd,U,ho,hu,hU⟩ := compact_pairs (X i) hh hx hg
  exact ⟨i,d,U,hd,ho,fun p hp q hq => hu ⟨(p,q),⟨hp,hq⟩,rfl⟩,hU⟩

open Tail Tail.Fan Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {N : ℕ} [NeZero N] {R : Body} {r : ℝ} {hn : 3 ≤ N} {hR : Regular N R}
theorem Reference.pair_alternatives {a : ℝ} (ha : 0 < a) (b : ℝ) (h₅ : 5 ≤ N) {m : ℕ} {A : Piece N → Prop}
    (B : Shear.Selection N A (Fin m)) (hm : 3 ≤ m)
    {P : Subdivision hn hR (∑ j, B.length j)} (hr : 0 < r)
    {S : Window.Schedule (P.n+1)} {e : Fin (S.degree+1) → Fin N}
    {X : Fin (S.degree+1) → Plane} (h : Reference P r S e X) :
    (∃ i, cornerTime 0 (e i) (X (previous i)) (X i) = elapsed P S i) ∨
    ((∃ w, timedChoice e X (elapsed P S) w) ∧
      ∀ w, timedChoice e X (elapsed P S) w → RapidSite w X a b) :=
by
  rcases h.alternatives h₅ B hm hr with hc | ⟨hw,hv⟩
  · exact .inl hc
  exact .inr ⟨hw,fun w h => (hv w h).site h (elapsed_pos S) ha b⟩

end Polygon.Transfer.NormalForm.Sectors


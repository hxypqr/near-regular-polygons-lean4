import Polygon.OrbitCylinderRoutes

/-! # From propagation on exhaustive physical circuits to integer twists -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark Axis Order
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

def RoutesTest (hn : 3 ≤ n) (hR : Regular n R) (hm : 4 ≤ m) :=
  ∀ S : Selection n (canonical h₅).available (Fin m), S.F = T.cleaned h₅ h₆ →
    T.Witnesses h₅ h₆ S ∧
    ∀ {k : ℕ} (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
      (hg : ∀ i, (O i).legal S.F), Complete S.F O → Routes hR h₅ S O →
      ∃ (b : Cutoff) (hb : Hexagon.Packet.Away b),
        NormalForm.Sectors.RegionWindows hn hR hb (family O S h₅ (by omega) hk hg)

theorem route_twists (H : CutTable n R) (hm : 4 ≤ m)
    (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
    (hg : ∀ i, (O i).legal (T.sample h₅ h₆)) (hc : Complete (T.sample h₅ h₆) O)
    (h : ∀ U : Layout n m, T.SameFrame U → U.RoutesTest h₅ h₆ hn hR hm) :
    IntegerTwists hn hR (T.sample h₅ h₆) O h₅ hm hk hg := by
  obtain ⟨B,hB⟩ := T.retwist (canonical h₅).edgePictures h₅ h₆ (canonical_reflects h₅)
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨U,hU,hx'⟩ := hB x hx
  have hM : ∀ i, (T.sample h₅ h₆ i).MatchesAt (U.cleaned h₅ h₆ i) (x i) := hx'
  refine ⟨U.cleaned h₅ h₆,hM,fun i => ((U.sample h₅ h₆ i).trimmedMotion
    (U.rowMotion (canonical h₅).edgePictures h₅ h₆ (canonical_reflects h₅) i)).toFirst h₅,?_⟩
  intro S hf
  have hg' : ∀ i, (O i).legal S.F := by
    rw [hf]
    exact fun i => (hg i).relabel hM
  have hc' : Complete S.F O := by
    refine ⟨hc.1,fun Y hY => hc.2 Y ?_⟩
    rw [hf] at hY
    intro j
    have he (i) := (hM i).1
    have hj (i) := (hM i).2.1
    simp only [he,hj]
    exact hY j
  obtain ⟨hw,ht⟩ := h U hU S hf
  obtain ⟨b,hb,hb'⟩ := ht O hk hg' hc'
    (U.routes h₅ h₆ S O H hf (by omega) hR hw hc')
  exact ⟨b,hb,hb'.approximation⟩

end Layout
end Polygon.Transfer.Shear.Core

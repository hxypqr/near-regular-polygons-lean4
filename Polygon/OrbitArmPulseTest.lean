import Polygon.OrbitArmUnique
import Polygon.OrbitArmPulseBridge

/-! # Marked launch data and retarded comparison for exhaustive routes -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark Axis Order
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

namespace Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

def PulseTest (hn : 3 ≤ n) (hR : Regular n R) (hm : 4 ≤ m) :=
  ∃ J : ∀ i, (T.sample h₅ h₆ i).Marked R,
  ∀ S : Selection n (canonical h₅).available (Fin m), S.F = T.genuine h₅ h₆ (cutTable h₅ hR) hR J →
    ∀ {k : ℕ} (O : Fin k → Order n m (Fin m)) (hk : 0 < k)
      (hg : ∀ i, (O i).legal S.F), Complete S.F O → Routes hR h₅ S O →
      ∃ (b : Cutoff) (hb : Hexagon.Packet.Away b),
        NormalForm.Sectors.PulseWindows hn hR hb (family O S h₅ (by omega) hk hg)

theorem PulseTest.shot {T : Layout n m} {h₅ : 5 ≤ n} {h₆ : n ≠ 6}
    {hm : 4 ≤ m} (H : T.PulseTest h₅ h₆ hn hR hm) :
    T.ShotTest h₅ h₆ (cutTable h₅ hR) hn hR hm := by
  obtain ⟨J,hJ⟩ := H
  refine ⟨J,?_⟩
  intro S he k O hk hg hc hr
  obtain ⟨b,hb,h⟩ := hJ S he O hk hg hc hr
  exact ⟨b,hb,h.bessel⟩

end Layout

def PulseData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hn : 3 ≤ n) (hR : Regular n R) :=
  ∀ (d : ℕ) (hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    T.PulseTest h₅ h₆ hn hR (by have := Nat.mul_pos hd (show 0 < n by omega); omega)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6}

theorem PulseData.shots (h : PulseData h₅ h₆ hn hR) : ShotData h₅ h₆ hn hR :=
  ⟨cutTable h₅ hR,fun d hd hdn T hc hj => (h d hd hdn T hc hj).shot⟩

end Polygon.Transfer.Shear.Core

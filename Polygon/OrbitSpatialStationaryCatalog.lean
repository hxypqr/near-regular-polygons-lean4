import Polygon.OrbitRouteIsolation
import Polygon.OrbitSpatialStationaryEstimates
import Polygon.OrbitSpatialEntry
import Polygon.OrbitArmInterceptCatalog

/-! # From stationary sector estimates to signed order recovery -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def StationaryData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.StationaryEstimates hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem StationaryData.catalogs (h : StationaryData h₅ h₆ H hn hK) : TwistCatalogs hn hK := by
  apply CircuitData.catalogs (h₅:=h₅) (h₆:=h₆) (H:=H)
  intro d hd hdn T ht hz S hf k O hk hg hc hr
  obtain ⟨I⟩ := isolated_window h₅ h₆ hK H T S hf O (by omega) hc
  obtain ⟨b,hb,hb'⟩ := (h d hd hdn T ht hz S hf O hk hg hc I).approximation I (by omega) hk hg
    (hr.inward (by omega) hk hg)
  exact ⟨b,hb,hb'⟩

end Polygon.Transfer.Shear.Core.Arms

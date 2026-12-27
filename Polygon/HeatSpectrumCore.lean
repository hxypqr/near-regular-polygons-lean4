import Polygon.OrbitAbsentFamily
import Polygon.HeatSpectrumWords
import Polygon.OrbitSpatialExactCatalog

/-! # Inverse conclusions from local symbols on physical samples

The physical sample maps, synchronization and the contribution of every
removed word are derived before applying the inverse-rank theorem. -/

noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def CoreData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.PhysicalCoreSymbols hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem CoreData.catalogs (h : CoreData h₅ h₆ H hn hK) : TwistCatalogs hn hK := by
  apply CircuitData.catalogs (h₅:=h₅) (h₆:=h₆) (H:=H)
  intro d hd hdn T ht hz S hf k O hk hg hc _
  obtain ⟨I⟩ := isolated_window h₅ h₆ hK H T S hf O (by omega) hc
  obtain ⟨b,hb,hb'⟩ := (h d hd hdn T ht hz S hf O hk hg hc I).isolated I
  exact ⟨b,hb,hb'⟩

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

theorem HexCoreSymbols.expansion (H : HexCoreSymbols hn hR) :
    Hexagon.Packet.Expansion hn hR := by
  intro j
  obtain ⟨C,hc,he⟩ := H.approximation j
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨A,hA⟩ := he x
  refine ⟨A,?_⟩
  filter_upwards [hA] with h hh s hs
  have ht := hh s hs
  rw [principalTrace,orientations]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)/2 - 1 = 1/2 by norm_num,
    show (3:ℝ)/2 - 3/4 = 3/4 by norm_num] at ht
  exact ht

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} {R : Body} {b : ℝ}

theorem core_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexCoreSymbols (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.CoreData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  have w : WaveRemainders hn hR := ⟨fun e => (hw e).expansion,
    fun h k => (((hg h k).catalogs).bands k).words⟩
  exact rank_complete hn hR hb w.data.path.physical.rank

theorem hexagon_core_complete (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexCoreSymbols (by decide) hR) : InverseConclusions 6 R 24 b :=
  core_complete (by decide) hR hb (fun e => by cases e; exact hw) (fun _ h => (h rfl).elim)

end Polygon

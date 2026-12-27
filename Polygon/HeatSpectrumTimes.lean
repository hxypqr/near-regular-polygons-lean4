import Polygon.HeatSpectrumMass
import Polygon.OrbitUnfoldTimes

/-! # The inverse problem from registration of reference clocks

One physical period for each cyclic class. There are no wave estimates
or equalities of integrals in the two registration conditions. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open OrbitMark OrbitFactor Hexagon Hexagon.Physical
variable {R : Body}

def HexTimes (hn : 3 ≤ 6) (hR : Regular 6 R) :=
  ∀ (j : Fin 12) (U : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    (A : HexSamples U.Q U.radius U.grid.clock), A.FineClock → Stage.HexFitted A →
      U.Times A.ordered (A.origins U.grid.Y U.step) Eq

theorem HexTimes.mass {hn : 3 ≤ 6} {hR : Regular 6 R} (h : HexTimes hn hR) :
    HexMass hn hR := fun j U A hf ha => Scan.hex_times ha (h j U A hf ha)

end Polygon.Transfer.NormalForm.Sectors.Unfold

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def TimeData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        let B := family O S h₅ (by omega) hk hg
        ∀ (U : NormalForm.Sectors.Unfold.Scan hn hK B)
          (A : NormalForm.Sectors.PhysicalSamples B U.Q U.radius U.grid.clock),
          U.Registered A → U.Times A.ordered (A.origins U.grid.Y) (Mark.Cyclic h₅ S O)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem TimeData.mass (h : TimeData h₅ h₆ H hn hK) : MassData h₅ h₆ H hn hK := by
  intro d hd hdn T ht hz S hf k O hk hg hc I U A ha
  have hp := Mark.multiplicity_pos h₅ S
  exact ⟨_,(inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne')),
    NormalForm.Sectors.Unfold.Scan.marked (by omega) hk hg hc ha
      (h d hd hdn T ht hz S hf O hk hg hc I U A ha)⟩

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

theorem time_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexTimes (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.TimeData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b :=
  mass_complete hn hR hb (fun e => (hw e).mass) (fun h k => (hg h k).mass)

theorem hexagon_time_complete (hR : Regular 6 R) (hb : 0 < b) (h : HexTimes (by decide) hR) :
    InverseConclusions 6 R 24 b :=
  hexagon_mass_complete hR hb h.mass

end Polygon

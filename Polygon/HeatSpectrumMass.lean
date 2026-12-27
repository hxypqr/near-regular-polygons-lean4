import Polygon.OrbitUnfoldLocal
import Polygon.OrbitDensityScaledComplete
import Polygon.HeatSpectrumCore

/-! # From real multiplicities at the reference polygon to the inverse conclusions

Both local trace estimates have already been proved in Unfold.Scan.measured.
The hypotheses below concern only finite sums of real spatial integrals. -/
noncomputable section

namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open OrbitMark OrbitFactor Hexagon Hexagon.Physical Hexagon.Packet
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body}

def OrdinaryMass (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n r k) :=
  ∀ (U : Scan hn hR B) (A : PhysicalSamples B U.Q U.radius U.grid.clock),
    U.Registered A → ∃ a : ℝ, a ≠ 0 ∧ U.Local A.ordered (A.origins U.grid.Y) a

def HexMass (hn : 3 ≤ 6) (hR : Regular 6 R) :=
  ∀ (j : Fin 12) (U : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    (A : HexSamples U.Q U.radius U.grid.clock), A.FineClock → Stage.HexFitted A →
      U.Local A.ordered (A.origins U.grid.Y U.step) 1

theorem HexMass.expansion {hn : 3 ≤ 6} {hR : Regular 6 R} (H : HexMass hn hR) :
    Hexagon.Packet.Expansion hn hR := by
  intro j
  obtain ⟨U,A,hf,hc⟩ := Scan.hex (hn:=hn) (hR:=hR) j
  have he := U.six hf hc (H j U A hf hc)
  refine ⟨U.grid.C,U.grid.hc,fun x => ?_⟩
  obtain ⟨M,hM⟩ := he x
  refine ⟨M,?_⟩
  filter_upwards [hM] with h hh s hs
  have ht := hh s hs
  rw [principalTrace,orientations]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)/2 - 1 = 1/2 by norm_num,
    show (3:ℝ)/2 - 3/4 = 3/4 by norm_num] at ht
  exact ht

end Polygon.Transfer.NormalForm.Sectors.Unfold

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def MassData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.Unfold.OrdinaryMass hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem MassData.scaled (h : MassData h₅ h₆ H hn hK) : ScaledData h₅ h₆ H hn hK := by
  intro d hd hd' T ht hz S hf k O hk hg hc I
  obtain ⟨U,A,hf',hA⟩ := NormalForm.Sectors.Unfold.Scan.general I (by omega) hk hg
  obtain ⟨a,ha,hm⟩ := h d hd hd' T ht hz S hf O hk hg hc I U A ⟨hf',hA⟩
  exact ⟨U.grid.C,U.grid.hc,a,ha,U.physical ⟨hf',hA⟩ hm⟩

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

theorem hexagon_mass_complete (hR : Regular 6 R) (hb : 0 < b)
    (h : HexMass (by decide) hR) : InverseConclusions 6 R 24 b := by
  have w : WaveRemainders (by decide) hR := ⟨fun e => by
    cases Subsingleton.elim e rfl
    exact h.expansion, fun _ h₆ => (h₆ rfl).elim⟩
  exact rank_complete (by decide) hR hb w.data.path.physical.rank

theorem mass_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexMass (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.MassData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  by_cases h : n ≤ 4
  · exact (low_complete hn h hR hb).1
  by_cases hx : n = 6
  · subst n
    exact hexagon_mass_complete hR hb (hw rfl)
  exact (hg (by omega) hx).scaled.complete hb

end Polygon

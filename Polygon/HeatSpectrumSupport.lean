import Polygon.HeatSpectrumHits

/-! # The geometric support test on scans constructed by the proof

This version does not require the caller to construct a scan. The weaker
existential test hits_complete may be used to refine the spatial mesh.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open OrbitMark OrbitFactor Hexagon Hexagon.Physical Hexagon.Packet
variable {R : Body}

def HexSupport (hn : 3 ≤ 6) (hR : Regular 6 R) :=
  ∀ j : Fin 12, ∀ (U : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    (A : HexSamples U.Q U.radius U.grid.clock), A.FineClock → Stage.HexTracked A →
      U.Hits A.ordered (A.origins U.grid.Y U.step) Eq

theorem HexSupport.hits {hn : 3 ≤ 6} {hR : Regular 6 R} (h : HexSupport hn hR) :
    HexHits hn hR := by
  intro j
  obtain ⟨U,A,hf,hc⟩ := Scan.tracked_hex (hn:=hn) (hR:=hR) j
  exact ⟨U,A,hf,hc,h j U A hf hc⟩

end Polygon.Transfer.NormalForm.Sectors.Unfold

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def SupportData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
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
          NormalForm.Sectors.Stage.Tracked A → U.Registered A →
            U.Hits A.ordered (A.origins U.grid.Y) (Mark.Cyclic h₅ S O)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem SupportData.hits (h : SupportData h₅ h₆ H hn hK) : HitData h₅ h₆ H hn hK := by
  intro d hd hd' T ht hz S hf k O hk hg hc I
  obtain ⟨U,A,ha,hb⟩ := NormalForm.Sectors.Unfold.Scan.tracked_general (hn:=hn) I (by omega) hk hg
  have hr : U.Registered A := ⟨ha.fitted,hb⟩
  exact ⟨U,A,ha,hr,h d hd hd' T ht hz S hf O hk hg hc I U A ha hr⟩

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

theorem hexagon_support_complete (hR : Regular 6 R) (hb : 0 < b)
    (h : HexSupport (by decide) hR) : InverseConclusions 6 R 24 b :=
  hexagon_hits_complete hR hb h.hits

theorem support_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexSupport (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.SupportData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b :=
  hits_complete hn hR hb (fun e => (hw e).hits) (fun h k => (hg h k).hits)

end Polygon

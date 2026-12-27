import Polygon.HeatSpectrumTimes
import Polygon.OrbitUnfoldHits

/-! # Inverse conclusions from one short cluster per physical representative

The only new predicate on a tracked scan is Hits, a statement about
which spatial gates have nonempty support, and how far apart hits lie.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open OrbitMark OrbitFactor Hexagon Hexagon.Physical Hexagon.Packet
variable {R : Body}

def HexHits (hn : 3 ≤ 6) (hR : Regular 6 R) :=
  ∀ j : Fin 12, ∃ (U : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    (A : HexSamples U.Q U.radius U.grid.clock), A.FineClock ∧ Stage.HexTracked A ∧
      U.Hits A.ordered (A.origins U.grid.Y U.step) Eq

theorem HexHits.expansion {hn : 3 ≤ 6} {hR : Regular 6 R} (H : HexHits hn hR) :
    Hexagon.Packet.Expansion hn hR := by
  intro j
  obtain ⟨U,A,hf,hc,hh⟩ := H j
  have ht := U.register _ _ hh (fun _ hE _ hw hp _ I i => U.hex_timed hw hp I hE hc i)
  have he := U.six hf hc.fitted (Scan.hex_times hc.fitted ht)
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

def HitData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        let B := family O S h₅ (by omega) hk hg
        ∃ (U : NormalForm.Sectors.Unfold.Scan hn hK B)
          (A : NormalForm.Sectors.PhysicalSamples B U.Q U.radius U.grid.clock),
          NormalForm.Sectors.Stage.Tracked A ∧ U.Registered A ∧
            U.Hits A.ordered (A.origins U.grid.Y) (Mark.Cyclic h₅ S O)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem HitData.scaled (h : HitData h₅ h₆ H hn hK) : ScaledData h₅ h₆ H hn hK := by
  intro d hd hd' T ht hz S hf k O hk hg hc I
  obtain ⟨U,A,ha,hr,hh⟩ := h d hd hd' T ht hz S hf O hk hg hc I
  have hu := U.register _ _ hh (fun _ hE _ hw hp _ J i => U.physical_timed hw hp J hE ha i)
  have hm := NormalForm.Sectors.Unfold.Scan.marked (by omega) hk hg hc hr hu
  have hn' := Mark.multiplicity_pos h₅ S
  exact ⟨U.grid.C,U.grid.hc,_,inv_ne_zero (Nat.cast_ne_zero.mpr hn'.ne'),U.physical hr hm⟩

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors.Unfold
variable {n : ℕ} {R : Body} {b : ℝ}

theorem hexagon_hits_complete (hR : Regular 6 R) (hb : 0 < b)
    (h : HexHits (by decide) hR) : InverseConclusions 6 R 24 b := by
  have w : WaveRemainders (by decide) hR := ⟨fun e => by
    cases Subsingleton.elim e rfl
    exact h.expansion, fun _ h₆ => (h₆ rfl).elim⟩
  exact rank_complete (by decide) hR hb w.data.path.physical.rank

theorem hits_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexHits (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.HitData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  by_cases h : n ≤ 4
  · exact (low_complete hn h hR hb).1
  by_cases hx : n = 6
  · subst n
    exact hexagon_hits_complete hR hb (hw rfl)
  exact (hg (by omega) hx).scaled.complete hb

end Polygon

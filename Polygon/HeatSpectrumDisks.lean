import Polygon.OrbitSeamCriteria

/-! # Inverse statements conditional on pointwise localisation

No estimate of an integrated trace and no identity of integrated wave
coefficients occurs in the new hypotheses. Constructing the geometric
chart families and checking the local tests remains open. -/

noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def DiskData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.PhysicalDiskCover hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}


theorem DiskData.core (h : DiskData h₅ h₆ H hn hK) : CoreData h₅ h₆ H hn hK := by
  intro d hd hdn T ht hz S hf k O hk hg hc I
  exact (h d hd hdn T ht hz S hf O hk hg hc I).core

end Polygon.Transfer.Shear.Core.Arms

namespace Polygon
open Transfer.Shear.Core Transfer.NormalForm.Sectors
variable {n : ℕ} {R : Body} {b : ℝ}

theorem disk_complete [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, HexDiskCover (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6),
      Arms.DiskData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    InverseConclusions n R (4*n) b := by
  exact core_complete hn hR hb (fun e => (hw e).core) (fun h k => (hg h k).core)

theorem hexagon_disk_complete (hR : Regular 6 R) (hb : 0 < b)
    (hw : HexDiskCover (by decide) hR) : InverseConclusions 6 R 24 b :=
  disk_complete (by decide) hR hb (fun e => by cases e; exact hw) (fun _ h => (h rfl).elim)

end Polygon

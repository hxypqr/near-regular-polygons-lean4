import Polygon.OrbitSpatialMixedSum
import Polygon.OrbitSpatialTipError

/-! # Capture a common mesh tolerance for the remaining radial estimates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}

variable {S : Window.Schedule (P.n+1)} {X : Fin (S.degree+1) → Plane}
    {e : Fin (S.degree+1) → Fin N} {l : Fin (S.degree+1) → Beam.Image}
    {d η : ℝ} {Y : Mesh P} {Z : Slab} {σ : Accuracy P}


def Discardable (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (a : ℝ) :=
  ∀ (Y : Mesh P) (Z : Slab) (w : Y.SlotWord S), Y.A.edge ∘ w = e →
    w ∈ Y.surviving r Z S → ∀ d : ℝ, 0 < d → d ≤ a →
    Y.Centered S w X d → Y.ShortPair Z d → ∀ {C D : Cutoff}, Surrounds D C →
    Mesh.InBand C D d → ∀ (x : space N) (q : ℝ),
    Rate q (Y.mixedValue Z C D x S w X (directSet e (elapsed P S) X) l)

def RadialControl (P : Subdivision hn hR L) (r : ℝ) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (X : Fin (S.degree+1) → Plane) (a : ℝ) :=
  ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
    (CornerPlan.plan e (elapsed P S) X hl).Located R →
    (CornerPlan.plan e (elapsed P S) X hl).RadialChange →
    Discardable P r S e X l a

lemma Mesh.ShortPair.relax (h : Y.ShortPair Z η) (he : η ≤ d) :
    Y.ShortPair Z d := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨h₀.trans_le he,by linarith,by linarith,by linarith,by linarith⟩

lemma Discardable.mono {a : ℝ} (h : Discardable P r S e X l a) (hd : d ≤ a) :
    Discardable P r S e X l d :=
  fun Y Z w he hw b hb hl => h Y Z w he hw b hb (hl.trans hd)

theorem common_control
    (h : ∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X,
      (CornerPlan.plan e (elapsed P S) X hl).Located R →
      (CornerPlan.plan e (elapsed P S) X hl).RadialChange →
      ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a) :
    ∃ a : ℝ, 0 < a ∧ RadialControl P r S e X a := by
  have he : ∀ᶠ a in 𝓝 (0:ℝ), RadialControl P r S e X a := by
    suffices ht : ∀ᶠ a in 𝓝 (0:ℝ), ∀ u : ↥(sheets e (elapsed P S) X),
        (CornerPlan.plan e (elapsed P S) X u.property).Located R →
        (CornerPlan.plan e (elapsed P S) X u.property).RadialChange →
        Discardable P r S e X u.val a from ht.mono fun _ ha l hl => ha ⟨l,hl⟩
    apply eventually_all.mpr
    rintro ⟨l,hl⟩
    by_cases hh : (CornerPlan.plan e (elapsed P S) X hl).Located R ∧
        (CornerPlan.plan e (elapsed P S) X hl).RadialChange
    · obtain ⟨b,hb,hu⟩ := h l hl hh.1 hh.2
      exact (eventually_lt_nhds hb).mono fun _ hd _ _ => hu.mono hd.le
    exact Eventually.of_forall fun _ h₁ h₂ => (hh ⟨h₁,h₂⟩).elim
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

end Polygon.Transfer.NormalForm.Sectors


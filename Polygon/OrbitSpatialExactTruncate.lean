import Polygon.OrbitSpatialExactSeries

/-! # Replacing every strict pulse by its finite classical symbol -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

abbrev SeriesBundle (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (J : Finset (Fin (S.degree+1))) :=
  ∀ i, i ∉ J → Y.VertexSeries Z S w i

def seriesBundle (H : ∀ i, i ∉ J → Y.Shielded Z S w i) : Y.SeriesBundle Z S w J :=
  fun i hi => (H i hi).series.some

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)

def truncatedPath (k : ℕ) (z : space N) (h : ℝ) : Pulse S :=
  fun i => if hi : i ∈ J then
    Beam.signed (beams (Y.A.edge ∘ w) (elapsed P S) X) (Y.slotApertures Z S) z h
      (elapsed P S) l i
  else (V i hi).packetAt k z h (elapsed P S i)

theorem truncated_measurable (k : ℕ) (z : space N) (h : ℝ) (i : Fin (S.degree+1)) :
    Measurable (fun v : (Plane × Plane) × ℝ =>
      Y.truncatedPath Z S w X J V l k z h i v.1.1 v.1.2 v.2) := by
  by_cases hi : i ∈ J
  · simp only [truncatedPath,dif_pos hi]
    exact Beam.signed_meas _ _ _ _ _ _
  simp only [truncatedPath,dif_neg hi]
  exact (V i hi).packet_measurable _ _ _ _

theorem truncated_error (k : ℕ) {b : ℝ} (hb : 0 < b) (i : Fin (S.degree+1)) :
    let A := beams (Y.A.edge ∘ w) (elapsed P S) X
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
      ∀ h : ℝ, 0 < h → ∀ p : ℝ, b ≤ |p| →
        ‖Y.partialPath Z S A J z h l i x y p -
          Y.truncatedPath Z S w X J V l k z h i x y p‖ ≤ M*h^(k+1) := by
  intro A
  by_cases hi : i ∈ J
  · refine ⟨0,le_rfl,Eventually.of_forall ?_⟩
    intro z K G x _ _ y _ _ h _ p _
    simp only [partialPath,truncatedPath,Beam.mixed,Beam.signed,if_pos hi,dif_pos hi]
    rw [show beamTimes P S = elapsed P S from rfl]
    simp only [A,sub_self,norm_zero,zero_mul,le_refl]
  obtain ⟨M,hM,he⟩ := (V i hi).packet_error k hb
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with z hz
  intro K G x hx hx' y hy hy' h hh p hp
  simp only [partialPath,truncatedPath,Beam.mixed,if_neg hi,dif_neg hi,Beam.actual_eq]
  exact hz G _ hx hx' _ hy hy' _ hh _ hp _

def truncatedValue (C D : Cutoff) (x : space N) (k : ℕ) (h s : ℝ) :=
  Y.imageIntegral C D (domain hn hR x h s) h S w
    (Y.truncatedPath Z S w X J V l k (h • s • x) h)

end Mesh
end Polygon.Transfer.NormalForm.Sectors

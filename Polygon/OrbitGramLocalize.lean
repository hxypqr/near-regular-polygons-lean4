import Polygon.OrbitGramResult
import Polygon.OrbitSpatialExactSheet

/-! # Uniform local estimates on the actual truncated densities -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


open MeasureTheory Hexagon.Packet CornerRate
open scoped ContDiff

namespace Mesh

def rawAmplitude (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (L : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) (C B : Cutoff) (x : space n)
    (k : ℕ) (h s : ℝ) (v : CycleSpace S.degree) :=
  (Y.slotPacket C B (domain hn hR x h s) (h • s • x) S w).amplitude v *
    ∏ i, Y.classicalFactor Z S w J L l k (h • s • x) h i
      (v.1 (previous i)) (v.1 i) (v.2 i)

theorem localized_stationary
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts)
    (hc : (plan _ _ _ hl).cuts.Nonempty)
    {p : Samples S.degree} (hp : ∀ i, 0 < p i) (x : space n) :
    let A := plan _ _ _ hl
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    let F := frame V A.entering H.unit
    let φ := fun q : ℝ × ℝ => Y.slotPhase S w V J l (q.1 • q.2 • x)
    let m := A.cuts.card
    ∃ (b : Samples S.degree) (D : Longitudinal.Chart S.degree (CycleSpace S.degree)),
      (∀ i, b i ^ 2 = 1) ∧ A.Patch b 0 p F D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set (Variables S.degree), IsCompact K ∧
      K ∈ 𝓝 ((0,p),0) ∧ K ⊆ D.g '' D.U ∧
      ∀ (Z : Slab) (L : Y.SeriesBundle Z S w J) (C B : Cutoff) (k : ℕ)
        (χ : ℝ → ℝ → CycleSpace S.degree → ℂ) (a : ℝ × ℝ → CycleSpace S.degree → ℂ),
      (∀ q ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables S.degree => a z.1 (F z.2)) (q,v)) →
      (∀ q ∈ slab δ, tsupport (a q ∘ F) ⊆ K) →
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ v,
        a (h,s) v = χ h s v * Y.rawAmplitude Z S w J L l C B x k h s v) →
      Rate ((m:ℝ)/2) (fun h s =>
        slotScale S J h * (∫ v, χ h s v * Y.classicalDensity Z S w V J L l C B
          (domain hn hR x h s) k (h • s • x) h v) -
        mainTerm m (A.readout b F D.U (firstAmplitude F φ a s)) h) := by
  intro A J F φ m
  obtain ⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub,ht⟩ := moving_stationary hl H hv hi hc hp x
  refine ⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub,fun Z L C B k χ a ha hs he => ?_⟩
  obtain ⟨M,hM⟩ := ht a ha hs
  refine ⟨M,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ))]
    with h hh (hh' : 0 < h) hδ' s h'
  have heq : (fun v => χ h s v * Y.classicalDensity Z S w V J L l C B
          (domain hn hR x h s) k (h • s • x) h v) =
      fun v => phase (φ (h,s) v / h) * a (h,s) v := by
    funext v
    rw [hh s h' v]
    simp only [φ,rawAmplitude,classicalDensity]
    ring
  rw [heq,slotScale,inv_pow,mul_comm _ ((√h:ℂ)⁻¹^J.card),mul_assoc]
  exact hM h ⟨hh',le_of_lt hδ'⟩ s h'

end Mesh

end Polygon.Transfer.NormalForm.Sectors


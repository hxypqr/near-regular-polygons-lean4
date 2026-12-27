import Polygon.OrbitGramOrbit
import Polygon.OrbitGramLocalize

/-! # Physical leading coefficient on a full translated orbit patch -/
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

def CornerPlan.coefficient (G : CornerPlan e T X) {E : Type} [MeasureSpace E]
    (b : Samples k) (F : Variables k ≃ᵐ E) (x : space n) (a : ℝ × ℝ → E → ℂ)
    (s : ℝ) (v : Variables k) :=
  (√(Gram.matrix (G.graphForm b) v).det)⁻¹ •
    (phase (s * v.1.2 0 * G.variation (fun _ => 1) x) * a (0,s) (F v))

namespace Mesh

set_option maxHeartbeats 1600000 in
theorem orbit_stationary
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts)
    (hc : (plan _ _ _ hl).cuts.Nonempty)
    {p : Samples S.degree} (hp : ∀ i, 0 < p i) (x : space n) :
    let A := plan _ _ _ hl
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    let F := frame V A.entering H.unit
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
        mainTerm m (A.coefficient b F x a s) h) := by
  intro A J F m
  let φ := fun q : ℝ × ℝ => Y.slotPhase S w V J l (q.1 • q.2 • x)
  obtain ⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub,ht⟩ := localized_stationary hl H hv hi hc hp x
  have hg := axis_derivative hl H hv hi p x
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hz (inter_mem (hd.isOpen.mem_nhds hd.mem) hg))
  refine ⟨b,D,hb,hd,δ,hδ,_,isCompact_closedBall _ r,Metric.closedBall_mem_nhds _ hr,
    fun _ h => hsub (hr' h).1,fun Z L C B k χ a ha hs he => ?_⟩
  have h := ht Z L C B k χ a ha (fun q hq v h => (hr' (hs q hq h)).1) he
  have hterm (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
      mainTerm m (A.readout b F D.U (firstAmplitude F φ a s)) t =
        mainTerm m (A.coefficient b F x a s) t := by
    have hq : (0,s) ∈ slab δ := slab_small hδ ⟨⟨le_rfl,(half_pos hδ).le⟩,hs'⟩
    unfold mainTerm
    congr 2
    apply integral_congr_ae
    filter_upwards with y
    by_cases hn : a (0,s) (F (axis S.degree y)) = 0
    · by_cases hu : axis S.degree y ∈ D.U <;>
        simp [readout,firstAmplitude,coefficient,hu,hn]
    obtain ⟨hu,hd'⟩ := (hr' (hs (0,s) hq (subset_tsupport _ hn))).2
    have h' : fderiv ℝ (liftPhase F φ) (0,s,axis S.degree y) (1,0) =
        s * y.2 * A.variation (fun _ => 1) x := hd' y rfl s
    simp only [readout,indicator_of_mem hu,firstAmplitude,MeasurableEquiv.symm_apply_apply,
      h',coefficient]
    rfl
  obtain ⟨M,hM⟩ := h
  refine ⟨M,?_⟩
  filter_upwards [hM] with t hn s hs'
  rw [← hterm s hs' t]
  exact hn s hs'

end Mesh

end Polygon.Transfer.NormalForm.Sectors


import Polygon.OrbitSeamStationary
import Polygon.OrbitSeamVariation

/-! # The reference coefficient of a full disk around an ordinary impact -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan MeasureTheory Hexagon.Packet CornerRate
namespace CornerPlan

namespace Join
variable (J : G.Join)

def coefficient {E : Type} [MeasureSpace E]
    (b : Samples k) (F : Variables k ≃ᵐ E) (x : space n) (a : ℝ × ℝ → E → ℂ)
    (s : ℝ) (v : Variables k) :=
  (√(Gram.matrix (G.graphForm b) v).det)⁻¹ •
    (phase (s * v.1.2 0 * J.variation (fun _ => 1) x) * a (0,s) (F v))

set_option maxHeartbeats 1600000 in
theorem stationary (H : G.Located R) (hn : 3 ≤ n) (hc : G.cuts.Nonempty)
    {p : Samples k} (hp : ∀ i, 0 < p i) (x : space n) :
    let F := frame X G.entering H.unit
    let m := G.cuts.card
    ∃ (b : Samples k) (D : Longitudinal.Chart k (CycleSpace k)),
      (∀ i, b i ^ 2 = 1) ∧ G.Patch b 0 p F D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set (Variables k), IsCompact K ∧
      K ∈ 𝓝 ((0,p),0) ∧ K ⊆ D.g '' D.U ∧
      ∀ (a : ℝ × ℝ → CycleSpace k → ℂ),
      (∀ q ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (q,v)) →
      (∀ q ∈ slab δ, tsupport (a q ∘ F) ⊆ K) →
      Rate ((m:ℝ)/2) (fun h s =>
        physicalMass k G.cutsᶜ.card (J.phaseAt (h • s • x)) (a (h,s)) h -
        mainTerm m (J.coefficient b F x a s) h) := by
  intro F m
  let φ := fun q : ℝ × ℝ => J.phaseAt (q.1 • q.2 • x)
  obtain ⟨b,D,hb,hd,δ,hδ,K,hK,hz,hsub,ht⟩ := J.moving_stationary H hn hc hp x
  have hg := J.axis_derivative H hn p x
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hz (inter_mem (hd.isOpen.mem_nhds hd.mem) hg))
  refine ⟨b,D,hb,hd,δ,hδ,_,isCompact_closedBall _ r,Metric.closedBall_mem_nhds _ hr,
    fun _ h => hsub (hr' h).1,fun a ha hs => ?_⟩
  have h := ht a ha (fun q hq v h => (hr' (hs q hq h)).1)
  have hterm (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
      mainTerm m (G.readout b F D.U (firstAmplitude F φ a s)) t =
        mainTerm m (J.coefficient b F x a s) t := by
    have hq : (0,s) ∈ slab δ := slab_small hδ ⟨⟨le_rfl,(half_pos hδ).le⟩,hs'⟩
    unfold mainTerm
    congr 2
    apply integral_congr_ae
    filter_upwards with y
    by_cases hn : a (0,s) (F (axis k y)) = 0
    · by_cases hu : axis k y ∈ D.U <;>
        simp [readout,firstAmplitude,coefficient,hu,hn]
    obtain ⟨hu,hd'⟩ := (hr' (hs (0,s) hq (subset_tsupport _ hn))).2
    have h' : fderiv ℝ (liftPhase F φ) (0,s,axis k y) (1,0) =
        s * y.2 * J.variation (fun _ => 1) x := hd' y rfl s
    simp only [readout,indicator_of_mem hu,firstAmplitude,MeasurableEquiv.symm_apply_apply,
      h',coefficient]
    rfl
  obtain ⟨M,hM⟩ := h
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ))]
    with t (ht' : 0 < t) ht'' s hs'
  rw [← hterm s hs' t]
  exact hM t ⟨ht',le_of_lt ht''⟩ s hs'

end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

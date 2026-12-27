import Polygon.OrbitSeamAction
import Polygon.OrbitSeamAnalytic

/-! # Stationary phase across the side identifications, with uniform error -/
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

theorem patch (H : G.Located R) (hc : G.cuts.Nonempty)
    {p : Samples k} (hp : ∀ i, 0 < p i) :
    let F := frame X G.entering H.unit
    ∃ (b : Samples k) (D : Longitudinal.Chart k (CycleSpace k)),
      (∀ i, b i ^ 2 = 1) ∧ G.Patch b 0 p F D ∧
      ∀ v ∈ D.U, J.phaseAt 0 (D.push v) = energy v := by
  intro F
  obtain ⟨b,hb,he⟩ := J.frame_action H
  obtain ⟨D,hd⟩ := H.spaced.patch hc hb hp F (frame_preserving _ _ _)
  refine ⟨b,D,hb,hd,fun v hv => ?_⟩
  rw [Longitudinal.Chart.push,hd.frame_eq]
  exact (he (D.g v).1.1 (D.g v).1.2 (D.g v).2).trans (hd.exact_phase v hv)

theorem moving_stationary (H : G.Located R) (hn : 3 ≤ n) (hc : G.cuts.Nonempty)
    {p : Samples k} (hp : ∀ i, 0 < p i) (x : space n) :
    let F := frame X G.entering H.unit
    let φ := fun q : ℝ × ℝ => J.phaseAt (q.1 • q.2 • x)
    let m := G.cuts.card
    ∃ (b : Samples k) (D : Longitudinal.Chart k (CycleSpace k)),
      (∀ i, b i ^ 2 = 1) ∧ G.Patch b 0 p F D ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set (Variables k), IsCompact K ∧
      K ∈ 𝓝 ((0,p),0) ∧ K ⊆ D.g '' D.U ∧
      ∀ a : ℝ × ℝ → CycleSpace k → ℂ,
      (∀ q ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (q,v)) →
      (∀ q ∈ slab δ, tsupport (a q ∘ F) ⊆ K) →
      ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) (δ/2), ∀ s ∈ Icc (0:ℝ) 1,
        ‖physicalMass k G.cutsᶜ.card (φ (h,s)) (a (h,s)) h -
          mainTerm m (G.readout b F D.U (firstAmplitude F φ a s)) h‖ ≤
          C * h ^ ((m:ℝ)/2) := by
  intro F φ m
  obtain ⟨b,D,hb,hd,he⟩ := J.patch H hc hp
  let ψ := fun r : ℝ => J.phaseAt (r • x)
  let v₀ : Variables k := ((0,p),0)
  have hs : ContDiffAt ℝ ω (fun z : ℝ × Variables k => ψ z.1 (F z.2)) (0,v₀) := by
    let f := fun z : ℝ × Variables k => (z.1 • x,z.2)
    have ht : ContDiffAt ℝ ω (fun z : space n × Variables k =>
        J.phaseAt z.1 (F z.2)) (f (0,v₀)) := by
      rw [show f (0,v₀) = (0,v₀) by simp [f]]
      exact J.analytic H hn p
    exact ht.comp _ (show ContDiffAt ℝ ω f (0,v₀) by unfold f; fun_prop)
  obtain ⟨δ,hδ,O,ho,hv',ha⟩ := along_exists (φ:=ψ) (F:=F) hs
  have hal : Along F φ (slab δ) O := by
    have hu : φ = fun w : ℝ × ℝ => ψ (w.1 * w.2) := by
      funext w
      simp only [φ,ψ,mul_smul]
    rw [hu]
    exact ha
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hv') hd.cover)
  have hk := isCompact_closedBall v₀ r
  have hm : G.cutsᶜ.card + m = k+1 := by
    rw [add_comm]
    exact (Finset.card_add_card_compl _).trans (Fintype.card_fin _)
  have heq : ∀ s, φ (0,s) = J.phaseAt 0 := by simp [φ]
  refine ⟨b,D,hb,hd,δ,hδ,_,hk,Metric.closedBall_mem_nhds _ hr,
    fun _ h => (hsub h).2,fun a h₁ h₂ => ?_⟩
  obtain ⟨C,hC⟩ := hd.frozen hδ hal heq he ho hk (fun _ h => (hsub h).1)
    (fun _ h => (hsub h).2) a h₁ h₂
  refine ⟨C,fun h hh s hs' => ?_⟩
  rw [← at_reference]
  exact hC h hh s hs' _ _ hm

end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors

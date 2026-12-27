import Polygon.OrbitGramFreeze
import Polygon.OrbitGramAction

/-! # Stationary phase for actual moving interior mixed words

The chart and the support neighbourhood are chosen before the amplitude.
Every jointly smooth amplitude family supported there has a uniform rate
for all interpolation parameters, including both endpoints. -/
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


open MeasureTheory Hexagon.Packet
open scoped ContDiff

def CornerPlan.firstAmplitude {j : ℕ} {E : Type} [MeasureSpace E] (F : Variables j ≃ᵐ E)
    (φ : ℝ × ℝ → E → ℝ) (a : ℝ × ℝ → E → ℂ) (s : ℝ) (y : E) :=
  phase (fderiv ℝ (liftPhase F φ) (0,s,F.symm y) (1,0)) * a (0,s) y

theorem CornerPlan.at_reference {j : ℕ} {E : Type} [MeasureSpace E] (F : Variables j ≃ᵐ E)
    (φ : ℝ × ℝ → E → ℝ) (a : ℝ × ℝ → E → ℂ) (s : ℝ) :
    movingAmplitude F φ a (0,s) = firstAmplitude F φ a s := by
  funext y
  simp only [movingAmplitude,phase_at_zero,firstAmplitude]

theorem Mesh.moving_stationary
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
      ∀ a : ℝ × ℝ → CycleSpace S.degree → ℂ,
      (∀ q ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables S.degree => a z.1 (F z.2)) (q,v)) →
      (∀ q ∈ slab δ, tsupport (a q ∘ F) ⊆ K) →
      ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) (δ/2), ∀ s ∈ Icc (0:ℝ) 1,
        ‖physicalMass S.degree J.card (φ (h,s)) (a (h,s)) h -
          mainTerm m (A.readout b F D.U (firstAmplitude F φ a s)) h‖ ≤
          C * h ^ ((m:ℝ)/2) := by
  intro A J F φ m
  obtain ⟨b,D,hb,hd,he⟩ := Mesh.physical_patch hl H hv hi hc H.spaced hp
  let ψ := fun r : ℝ => Y.slotPhase S w V J l (r • x)
  let v₀ : Variables S.degree := ((0,p),0)
  have hs : ContDiffAt ℝ ω (fun z : ℝ × Variables S.degree => ψ z.1 (F z.2)) (0,v₀) := by
    let f := fun z : ℝ × Variables S.degree => (z.1 • x,z.2)
    have ht : ContDiffAt ℝ ω (fun z : space n × Variables S.degree =>
        Y.slotPhase S w V J l z.1 (F z.2)) (f (0,v₀)) := by
      rw [show f (0,v₀) = (0,v₀) by simp [f]]
      exact Mesh.slotPhase_analytic hl H p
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
  have hj : A.cutsᶜ = J := compl_compl _
  have hm : J.card + m = S.degree+1 := by
    rw [← hj,add_comm]
    exact (Finset.card_add_card_compl _).trans (Fintype.card_fin _)
  have heq : ∀ s, φ (0,s) = Y.slotPhase S w V J l 0 := by simp [φ]
  refine ⟨b,D,hb,hd,δ,hδ,_,hk,Metric.closedBall_mem_nhds _ hr,
    fun _ h => (hsub h).2,fun a h₁ h₂ => ?_⟩
  obtain ⟨C,hC⟩ := hd.frozen hδ hal heq he ho hk (fun _ h => (hsub h).1)
    (fun _ h => (hsub h).2) a h₁ h₂
  refine ⟨C,fun h hh s hs' => ?_⟩
  rw [← at_reference]
  exact hC h hh s hs' _ _ hm

end Polygon.Transfer.NormalForm.Sectors


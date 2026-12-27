import Polygon.OrbitGramCovector
import Polygon.OrbitGramResult

/-! # On the stationary plane the variation is linear in frequency and independent of time -/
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

lemma lift_deriv {W D : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {g : W × D → ℝ}
    {v : D} (hg : DifferentiableAt ℝ g (0,v)) {L : W →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun z => g (z,v)) L 0) (x : W) (s : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ × D => g (z.1 • z.2.1 • x,z.2.2)) (0,s,v) (1,0) = s * L x := by
  let f := fun z : ℝ × ℝ × D => (z.1 • z.2.1 • x,z.2.2)
  have h : DifferentiableAt ℝ g (f (0,s,v)) := by simpa [f] using hg
  have hf := h.comp (0,s,v) (show DifferentiableAt ℝ f (0,s,v) by unfold f; fun_prop)
  let w := fun t : ℝ => (t,s,v)
  have hw : HasDerivAt w (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ (s,v))
  apply (hf.hasFDerivAt.comp_hasDerivAt (f:=w) 0 hw).unique
  have hx : HasDerivAt (fun t : ℝ => t • s • x) (s • x) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (s • x)
  have hz : HasFDerivAt (fun z => g (z,v)) L ((0:ℝ) • s • x) := by simpa using hL
  rw [← smul_eq_mul,← map_smul]
  exact hz.comp_hasDerivAt (f:=fun t : ℝ => t • s • x) (0:ℝ) hx

set_option maxHeartbeats 700000 in
theorem Mesh.axis_derivative
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts)
    (p : Samples S.degree) (x : space n) :
    let A := plan _ _ _ hl
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    let F := frame V A.entering H.unit
    let φ := fun q : ℝ × ℝ => Y.slotPhase S w V J l (q.1 • q.2 • x)
    ∀ᶠ v in 𝓝 (((0,p),0) : Variables S.degree), ∀ r : ℝ × ℝ, v = axis S.degree r →
      ∀ s : ℝ, fderiv ℝ (liftPhase F φ) (0,s,v) (1,0) =
        s * r.2 * A.variation (fun _ => 1) x := by
  intro A J F φ
  let g := fun z : space n × Variables S.degree => Y.slotPhase S w V J l z.1 (F z.2)
  let v₀ : Variables S.degree := ((0,p),0)
  have hg : ContDiffAt ℝ ω g (0,v₀) := Mesh.slotPhase_analytic hl H p
  have ht : Tendsto (fun v => ((0:space n),v)) (𝓝 v₀) (𝓝 (0,v₀)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu : Tendsto (fun v : Variables S.degree => v.1.1) (𝓝 v₀) (𝓝 0) :=
    continuousAt_fst.fst.tendsto
  filter_upwards [ht.eventually (hg.eventually (by simp)),
    hu.eventually (Mesh.slotPhase_variation hl H hv hi)] with v hg' hs r hr s
  have h := lift_deriv (g:=g) (v:=v) (hg'.differentiableAt (by simp))
    (L:=r.2 • A.variation (fun _ => 1)) (by
      rw [hr] at hs ⊢
      have hq := hs (fun _ => r.2)
      rw [A.constant_variation] at hq
      exact hq) x s
  rw [mul_assoc]
  exact h

end Polygon.Transfer.NormalForm.Sectors


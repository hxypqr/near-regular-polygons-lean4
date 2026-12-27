import Polygon.OrbitGramVariation

/-! # A single linear form for every point on the translated critical set -/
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


namespace CornerPlan

def variation (G : CornerPlan e T X) (p : Samples k) : space n →L[ℝ] ℝ :=
  ∑ i, p i • fderiv ℝ (G.slide i 0 0) 0

theorem Located.variation (H : G.Located R) (hn : 3 ≤ n) :
    ∀ᶠ u : Samples k in 𝓝 0, ∀ p : Samples k, HasFDerivAt
      (fun z => Beam.action (beams e T X) G.cutsᶜ z T G.image
        (G.leaveAt u ∘ previous) (G.arriveAt u) p) (G.variation p) 0 := by
  have hf : ∀ᶠ u : Samples k in 𝓝 0, ∀ i, HasFDerivAt
      (G.slide i (u (previous i)) (u i)) (fderiv ℝ (G.slide i 0 0) 0) 0 := by
    refine eventually_all.mpr fun i => ?_
    have hg : Tendsto (fun u : Samples k => (u (previous i),u i)) (𝓝 0) (𝓝 0) :=
      ((continuous_apply _).prodMk (continuous_apply _)).continuousAt.tendsto
    exact hg.eventually (H.slide_variation hn i)
  filter_upwards [hf] with u hu p
  exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    ((hu i).sub_const (T i)).const_mul (p i))

theorem constant_variation (G : CornerPlan e T X) (r : ℝ) :
    G.variation (fun _ => r) = r • G.variation (fun _ => 1) := by
  simp only [variation,one_smul,Finset.smul_sum]

end CornerPlan

theorem Mesh.slotPhase_variation
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) V)
    (H : (plan _ _ _ hl).Located R)
    (hv : ¬(plan _ _ _ hl).Varies R) (hi : ∀ i, V i ∈ interior R.pts) :
    let A := plan _ _ _ hl
    let F := frame V A.entering H.unit
    let J := directSet (Y.A.edge ∘ w) (elapsed P S) V
    ∀ᶠ u : Samples S.degree in 𝓝 0, ∀ p : Samples S.degree, HasFDerivAt
      (fun z => Y.slotPhase S w V J l z (F ((u,p),0))) (A.variation p) 0 := by
  intro A F J
  have hj : A.cutsᶜ = J := compl_compl _
  filter_upwards [H.variation hn] with u hu p
  have hx : F ((u,p),0) = (A.arriveAt u,p) := by
    simp only [F,frame_apply,Pi.zero_apply,zero_smul,add_zero]
    rfl
  have hy : A.arriveAt u = A.leaveAt u := by
    funext i
    rw [arriveAt,leaveAt,H.align hv (hi i)]
  simp only [hx,Mesh.slotPhase,← hj]
  have h := hu p
  rw [← hy] at h
  exact h

end Polygon.Transfer.NormalForm.Sectors


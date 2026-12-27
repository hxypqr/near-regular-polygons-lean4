import Polygon.OrbitHexWaveSommerfeldMixedRadial
import Polygon.OrbitRouteStrictTolerance

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

namespace Mobile
open Mesh CornerPlan

private lemma link_integrable {f : Plane → ℂ} (hf : Integrable f)
    {U V : Plane → Plane → ℝ → ℂ}
    (hm : Measurable (fun v : (Plane × Plane) × ℝ => U v.1.1 v.1.2 v.2))
    (hn : Measurable (fun v : (Plane × Plane) × ℝ => V v.1.1 v.1.2 v.2))
    (a b : Plane) (p q : ℝ)
    (hA : ∃ A : ℝ, ∀ x y, ‖U x y p‖ ≤ A)
    (hB : ∃ B : ℝ, ∀ x y, ‖V x y q‖ ≤ B) :
    Integrable (fun y => f y * U a y p * V y b q) := by
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  have hl : Measurable (fun y => U a y p) :=
    hm.comp (show Measurable (fun y : Plane => ((a,y),p)) by fun_prop)
  have hr : Measurable (fun y => V y b q) :=
    hn.comp (show Measurable (fun y : Plane => ((y,b),q)) by fun_prop)
  exact (hf.mul_bdd hl.aestronglyMeasurable (Eventually.of_forall fun y => hA a y)).mul_bdd
    hr.aestronglyMeasurable (Eventually.of_forall fun y => hB y b)

variable {j : Fin N} {ε δ : ℝ}

lemma tick_decay (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S)
    {σ : ℝ} (hp : RadialPatch hn hR j (X i) ε σ) (hs : d ≤ σ)
    (hδ : 0 < δ) (hδ' : δ ≤ σ)
    {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hsup : Function.support f ⊆ Y.A.supports (w i))
    (he : Beam.TickDecay hn hR j (X (previous i)) (X i) (X (i+1)) d ε hδ
      f (Y.siteKernel Z S w X J l i) (Y.siteKernel Z S w X J l (i+1))) :
    Beam.SiteDecay hn hR (X (previous i)) (X (i+1)) d f
      (Y.siteKernel Z S w X J l i) (Y.siteKernel Z S w X J l (i+1)) := by
  intro k
  obtain ⟨B,hB,ht⟩ := he k
  let M := volume.real (closedBall (X i) ε)
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  intro h hh z hz hg a ha ha' c hc' hc'' p hp' q hq
  have hm (u : Fin (S.degree+1)) : Measurable (fun v : (Plane × Plane) × ℝ =>
      Y.siteKernel Z S w X J l u z h v.1.1 v.1.2 v.2) :=
    Beam.mixed_meas (beams (Y.A.edge ∘ w) (elapsed P S) X) J (Y.slotApertures Z S)
      hg h (elapsed P S) l u
  have hK := Y.fine.smooth.support (w i)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hK (isClosed_tsupport f)
      (closure_minimal hsup (isClosed_tsupport _)))
  have hF := link_integrable hi (U:=Y.siteKernel Z S w X J l i z h)
    (V:=Y.siteKernel Z S w X J l (i+1) z h) (hm i) (hm (i+1)) a c p q
    (Y.siteKernel_finite Z S w X J l hg h p i)
    (Y.siteKernel_finite Z S w X J l hg h q (i+1))
  rw [mul_right_comm B M]
  refine hp.tick_bound (closedBall_subset_closedBall hs hz) hδ hδ' hF.integrableOn ?_
    (mul_nonneg hB (pow_nonneg hh.1.le k)) ?_
  · intro y hy
    apply closedBall_subset_closedBall hs (hc.full_support hw i (hsup ?_))
    intro h₀
    apply hy
    simp only [h₀,zero_mul]
  exact fun y hy hy' => ht h hh z hz hg a ha ha' y hy hy' c hc' hc'' p hp' q hq

end Mobile
end Polygon.Transfer.NormalForm.Sectors

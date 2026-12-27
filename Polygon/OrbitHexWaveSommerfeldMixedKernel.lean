import Polygon.OrbitHexWaveSommerfeldMixedSite

/-! Interior integrability for the pair of kernels at an arbitrary
radial site, including either or both unexpanded corner pulses. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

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

namespace Mesh

lemma siteKernel_actual (hj : i ∉ J) :
    Y.siteKernel Z S w X J l i =
    (fun z h u v p => (beams (Y.A.edge ∘ w) (elapsed P S) X i).actual
      (Y.slotApertures Z S i) z u v h p (elapsed P S i)) := by
  funext z h u v p
  rw [siteKernel,partialPath,Beam.mixed,if_neg hj]
  rfl

lemma siteKernel_signed (hj : i ∈ J) :
    Y.siteKernel Z S w X J l i =
    (fun z h u v p => Beam.sign (l i) *
      (beams (Y.A.edge ∘ w) (elapsed P S) X i).pulse (l i)
        (Y.slotApertures Z S i) z u v h p (elapsed P S i)) := by
  funext z h u v p
  rw [siteKernel,partialPath,Beam.mixed,if_pos hj]
  rfl

variable (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) {z : space N} {K : Body}

lemma siteKernel_finite (hg : Tail.Fan.NormalData K z) (h p : ℝ) (j : Fin (S.degree+1)) :
    ∃ M : ℝ, ∀ a b : Plane, ‖Y.siteKernel Z S w X J l j z h a b p‖ ≤ M := by
  by_cases hj : j ∈ J
  · obtain ⟨M,_,he⟩ := Beam.signed_cost (N:=N) (Y.slotApertures Z S j)
    rw [siteKernel_signed hj]
    exact ⟨M*(1+|p/h|),fun _ _ => he _ _ _ _ _ _ _ _⟩
  have hδ := hg.gap (Y.A.edge (w j))
  obtain ⟨M,_,he⟩ := (Y.slotApertures Z S j).universal (sub_pos.mpr hδ.2)
  rw [siteKernel_actual hj]
  refine ⟨M*(1+|p/h|),fun a b => ?_⟩
  simp only [Beam.actual_eq]
  exact he _ hδ le_rfl _ _ _ _ _

lemma site_integrable (hg : Tail.Fan.NormalData K z) (i : Fin (S.degree+1))
    (h p q : ℝ) (a b : Plane) :
    Integrable (fun y : Plane => (Y.A.m (w i)).f y *
      Y.siteKernel Z S w X J l i z h a y p *
      Y.siteKernel Z S w X J l (i+1) z h y b q) := by
  have hm (j : Fin (S.degree+1)) : Measurable (fun v : (Plane × Plane) × ℝ =>
      Y.siteKernel Z S w X J l j z h v.1.1 v.1.2 v.2) :=
    Beam.mixed_meas (beams (Y.A.edge ∘ w) (elapsed P S) X) J (Y.slotApertures Z S)
      hg h (elapsed P S) l j
  have hf : Integrable (Y.A.m (w i)).f := (Y.fine.smooth.smooth (w i)).continuous.integrable_of_hasCompactSupport
    (Y.fine.smooth.support (w i))
  exact link_integrable hf (U:=Y.siteKernel Z S w X J l i z h)
    (V:=Y.siteKernel Z S w X J l (i+1) z h) (hm i) (hm (i+1)) a b p q
    (Y.siteKernel_finite Z S w X J l hg h p i)
    (Y.siteKernel_finite Z S w X J l hg h q (i+1))

end Mesh
end Polygon.Transfer.NormalForm.Sectors


import Polygon.OrbitHexWindowExactSpeed

/-! # Stability of the true mesh weights under moving basepoints and sites

The Lipschitz constant is for the fixed mesh and word. It is independent
of the sample time, including near all reflections and vertex visits. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))}

namespace HexSamples

def sites (A : HexSamples P r F) (hE : Isolated E) (i : Fin 48) (t : ℝ) :=
  (A.ordered E hE).read (HexCurve.sample P (A.route i) t)

lemma sites_nonexpanding (A : HexSamples P r F) (hE : Isolated E) (i : Fin 48) (s t : ℝ) :
    dist (A.sites hE i s) (A.sites hE i t) ≤ dist s t := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro l
  exact (dist_le_pi_dist (HexCurve.sample P (A.route i) s)
    (HexCurve.sample P (A.route i) t) ((A.ordered E hE).sites l).val).trans
      ((A.physical i).nonexpanding P s t)

theorem perturbation (A : HexSamples P r F) (hE : Isolated E)
    (Y : Mesh P) (w : Y.SlotWord (F E)) (i : Fin 48) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 (baseLength (trials j)),
      ∀ u Z, dist Z (A.sites hE i u) + dist u t ≤ 1 →
        |Y.baseWeight r Z w - A.weights Y E w i t| ≤ B * (dist Z (A.sites hE i u) + dist u t) := by
  let V := A.sites hE i
  have hv : Continuous V :=
    (show LipschitzWith 1 V from LipschitzWith.of_dist_le_mul fun s t => by
      simpa using A.sites_nonexpanding hE i s t).continuous
  let L := baseLength (trials j)
  obtain ⟨a,ha⟩ := ((isCompact_Icc (a:=0) (b:=L)).image hv).isBounded.subset_closedBall 0
  let B := Metric.closedBall (0 : Fin ((F E).degree+1) → Plane) (a+1)
  have hd := Y.baseWeight_smooth r w
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨b,hb⟩ := hB.exists_bound_of_continuousOn (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨|b|,abs_nonneg _,?_⟩
  intro t ht u Z hu
  have h₁ : dist Z (V t) ≤ dist Z (V u) + dist u t :=
    (dist_triangle Z (V u) (V t)).trans
      (add_le_add le_rfl (A.sites_nonexpanding hE i u t))
  have h₂ : dist (V t) 0 ≤ a := Metric.mem_closedBall.mp (ha ⟨t,ht,rfl⟩)
  have h₃ : Z ∈ B := Metric.mem_closedBall.mpr
    ((dist_triangle Z (V t) 0).trans ((add_le_add (h₁.trans hu) h₂).trans_eq (add_comm _ _)))
  have h₄ : V t ∈ B := Metric.mem_closedBall.mpr (by linarith)
  have hm := (convex_closedBall (0 : Fin ((F E).degree+1) → Plane) (a+1)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) hb h₄ h₃
  rw [Real.norm_eq_abs,←dist_eq_norm] at hm
  simp only [weights,dif_pos hE]
  exact hm.trans (mul_le_mul (le_abs_self _) h₁ dist_nonneg (abs_nonneg _))

end HexSamples
end Polygon.Transfer.NormalForm.Sectors


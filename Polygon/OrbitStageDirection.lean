import Polygon.OrbitStageAxis

/-! # Directions of actual short flights at the observed points -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open Shear Shear.Billiard Ray
open HexCurve (glue)
open scoped Fin.CommRing
variable {p q r v u : Plane} {a b c s t : ℝ} {f g V W : ℝ → Plane}


open Shear.Billiard.Angular Coherent.Moving Unfold

lemma normalized (hu : 0 ≤ a) (h : ‖a • v‖ = b) : a • v = b • unitDir v := by
  rw [←h,norm_smul,Real.norm_of_nonneg hu,mul_smul,Angular.radial]

lemma positive_direction (hu : 0 < a) (x : Plane) : unitDir (a • x) = unitDir x := by
  rw [unitDir,unitDir,norm_smul,Real.norm_of_nonneg hu.le,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hu.ne',mul_one]

lemma before_chart (hn : 3 ≤ n) (hR : Regular n R)
    {l : Option (Fin n)} (h : diskChart 0 R p a l) (i : Fin n) :
    a ≤ dist p (tip i) := by
  have H := Billiard.regular hn hR
  by_contra! h₀
  have hp := mem_ball.mpr ((dist_comm _ _).trans_lt h₀)
  cases l with
  | none => exact (H.vertex_frontier i).2 (h hp)
  | some j =>
    obtain ⟨_,_,_,h₁⟩ := h
    exact Set.disjoint_left.mp (H.table.noVertex j)
      (((h₁ _ hp).2.2.2 (H.vertex_frontier i)).1) (H.vertex i)

lemma develop (w : List (Fin n)) (p q : Plane) (t : ℝ) :
    let u := unitDir (Path.iso 0 w q - p)
    let v := unitDir (q - Path.iso 0 w.reverse p)
    q + t • v - Path.iso 0 w.reverse (p + t • u) = dist (Path.iso 0 w q) p • v := by
  intro u v
  have hs := Straight.segment 0 w p q (t - dist (Path.iso 0 w q) p)
  have he : Path.iso 0 w.reverse (p+t • u) = q + (t-dist (Path.iso 0 w q) p) • v := by
    apply (Path.iso 0 w).injective
    rw [Path.iso_reverse]
    rw [show (Path.iso 0 w) ((Path.iso 0 w)⁻¹ (p+t • u)) = p+t • u by simp]
    unfold line at hs
    rw [show dist (Path.iso 0 w q) p + (t-dist (Path.iso 0 w q) p) = t by ring] at hs
    exact hs.symm
  rw [he,sub_smul]
  abel

variable {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}
    {l : Fin (S.degree+1) → Beam.Image} {m₀ : Fin (S.degree+1) → Option (Fin n)}
    {u₀ : Fin (S.degree+1) → Letter}

lemma incoming
    (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center (ray ∘ u₀))
    (hE : Encoded P ℓ S (Y.A.edge ∘ w) u₀ A.center)
    (hm : Sheet A m₀) (ht : |t| ≤ A.d)
    (hX : X = I.G.arriveAt (fun _ => t)) (i) :
    ∃ z : ℝ, 0 < z ∧
      X i - source ((Y.A.edge ∘ w) i) (u₀ i) (X (previous i)) = z • I.G.entering i := by
  have hu : i ∈ I.G.cuts ↔ u₀ i = 0 := by
    rw [Mesh.Seed.G,CornerPlan.plan,Finset.mem_compl,hE.direct_iff A.high A.pos,not_not]
  let j := (Y.A.edge ∘ w) i
  by_cases h : u₀ i = 0
  · let c := tip (j+1)
    have h₁ := hm.2.self_of_nhds i
    rw [regular_zero hn hR] at h₁
    have h₂ : 4*A.d ≤ dist (A.center i) c := before_chart hn hR h₁ _
    have h₃ : I.G.entering i = unitDir (A.center i - c) := by
      rw [entering,CornerPlan.before,if_pos (hu.mpr h)]
    refine ⟨dist (A.center i) c+t,by linarith [(abs_le.mp ht).1,Y.positive,A.short.1,A.margin],?_⟩
    rw [hX,arriveAt,source,if_pos h,add_smul,h₃,dist_eq_norm,Angular.radial]
    change A.center i + t • unitDir (A.center i-c) - c = _
    abel
  let b := developments (Y.A.edge ∘ w) I.G.image i
  have h₁ : I.G.entering i = unitDir (A.center i - Path.iso 0 b.reverse (A.center (previous i))) := by
    rw [entering,CornerPlan.before,if_neg (mt hu.mp h)]
  have h₂ : I.G.entering (previous i) = unitDir (Path.iso 0 b (A.center i) - A.center (previous i)) := by
    rw [I.aligned,leaving,CornerPlan.after,show previous i + 1 = i by rw [previous_sub,sub_add_cancel],
      if_neg (mt hu.mp h)]
  refine ⟨dist (Path.iso 0 b (A.center i)) (A.center (previous i)),
    (I.located.direct_time _ (mt hu.mp h)).symm ▸ elapsed_pos S i,?_⟩
  have he : source j (u₀ i) = Path.iso 0 b.reverse := by
    funext x
    simp [source,h,b,developments,Mesh.Seed.G,CornerPlan.plan,j]
  rw [hX,arriveAt,arriveAt,show (Y.A.edge ∘ w) i = j from rfl,congrFun he,h₁,h₂]
  exact develop _ _ _ _

end Stage
end Polygon.Transfer.NormalForm.Sectors

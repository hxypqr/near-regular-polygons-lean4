import Polygon.OrbitStageDirection

/-! # Propagation across one observation disk -/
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
variable {x y : Plane} {l : Option (Fin n)} {d : ℝ}

lemma fold_body (H : Arena (0:space n) R) (hy : y ∈ R.pts) :
    foldSite 0 y l = y := by
  cases l with
  | none => rfl
  | some i => rw [foldSite,if_pos ((H.inside _).mp hy i)]

lemma advance (hn : 3 ≤ n) (hR : Regular n R)
    (hc : diskChart 0 R p (4*d) l) (hd : 0 < d)
    (hx : dist x p ≤ d) (hx' : dist (x+t • unitDir u) p ≤ d) (hy : y ∈ interior R.pts)
    (hf : Segment n x y u v t) (ht : t ≤ 2*d) :
    y = foldSite 0 (x+t • unitDir u) l := by
  have H := Billiard.regular hn hR
  rcases hf with ⟨he,a,_,ha,_,h,_⟩ | ⟨q,i,hi,hqy,_,he,a,_,ha,_,h,_⟩ | ⟨i,_,he,_⟩
  · have h₁ : y-x = t • unitDir u := by
      rw [h]
      apply normalized ha
      rw [←h,←dist_eq_norm,dist_comm,he]
    rw [←h₁,show x+(y-x)=y by abel,fold_body H (interior_subset hy)]
  · have h₁ : reflectSide i 0 y - x = t • unitDir u := by
      rw [h]
      apply normalized ha
      rw [←h,←dist_eq_norm,he]
    have h₂ : dist q (reflectSide i 0 y) = dist q y := by
      simpa only [reflect_fixed hi] using mirror_dist hn i q y
    rw [←h₁,show x+(reflectSide i 0 y-x) = reflectSide i 0 y by abel] at hx'
    have h₄ := hc.label H hi (show q ∈ ball p (4*d) by
      rw [mem_ball];linarith [dist_triangle q (reflectSide i 0 y) p])
    rw [←h₁,show x+(reflectSide i 0 y-x)=reflectSide i 0 y by abel,h₄,foldSite_mirror H hi,fold_body H (interior_subset hy)]
    exact fun h => ((H.strict _).mp hy i).ne h |>.elim
  have h₁ := before_chart hn hR hc i
  linarith [dist_triangle (tip i) x p,dist_comm (tip i) p,dist_comm (tip i) x,
    dist_nonneg (x:=y) (y:=tip i)]

lemma retreat (hn : 3 ≤ n) (hR : Regular n R)
    (hc : diskChart 0 R p (4*d) l) (hd : 0 < d)
    (hx : dist x p ≤ d) (hy : y ∈ interior R.pts)
    (hf : Segment n y x v u t) (ht : t ≤ 2*d) :
    y = foldSite 0 (x-t • unitDir u) l := by
  have H := Billiard.regular hn hR
  rcases hf with ⟨he,_,a,_,ha,_,h⟩ | ⟨q,i,hi,hqx,_,he,_,a,_,ha,_,h⟩ | ⟨i,he,_⟩
  · have h₁ : x-y = t • unitDir u := by
      rw [h]
      apply normalized ha
      rw [←h,←dist_eq_norm,dist_comm,he]
    rw [←h₁,sub_sub_cancel,fold_body H (interior_subset hy)]
  · have h₁ : x - reflectSide i 0 y = t • unitDir u := by
      rw [h]
      apply normalized ha
      rw [←h,←dist_eq_norm,←mirror_dist hn i x (reflectSide i 0 y),mirror_twice hn,he]
    have h₂ := hc.label H hi (show q ∈ ball p (4*d) by
      rw [mem_ball];linarith [dist_triangle q x p])
    rw [←h₁,sub_sub_cancel,h₂,foldSite_mirror H hi,fold_body H (interior_subset hy)]
    exact fun h => ((H.strict _).mp hy i).ne h |>.elim
  have h₁ := before_chart hn hR hc i
  linarith [dist_triangle (tip i) x p,dist_comm (tip i) p]

lemma aligned_velocity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : a • u = b • v)
    (hv : ‖v‖ = 1) : unitDir u = v := by
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with rfl|h'
    · have hu := congrArg norm h
      rw [zero_smul,norm_zero,norm_smul,hv,mul_one,Real.norm_of_nonneg hb.le] at hu
      exact (hb.ne hu).elim
    exact h'
  rw [←positive_direction ha' u,h,positive_direction hb v]
  rw [unitDir,hv,inv_one,one_smul]

end Stage
end Polygon.Transfer.NormalForm.Sectors

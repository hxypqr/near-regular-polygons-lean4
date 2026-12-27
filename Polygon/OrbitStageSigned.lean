import Polygon.OrbitStageTimeline

/-! # Two supported observations agree in the overlap of their time charts -/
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


open Coherent.Moving Unfold
variable {ρ : Accuracy P} {A : Spot Y Z ℓ η ρ S w}
    {l : Fin (S.degree+1) → Beam.Image} {m₀ : Fin (S.degree+1) → Option (Fin n)}
    {X₀ : ℝ → Fin (S.degree+1) → Plane}

theorem signed_interval (hd : Extended ℓ ρ) (hs : Stable ℓ ρ) (hr : 0 < m)
    (hf : A.Fixed m) (hm : Sheet A m₀) (F : Mobile Y Z)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (hX : Moves P S X₀) (ht : t ∈ Icc 0 L)
    (hi : ∀ i, X₀ t i ∈ interior R.pts) (hF : F.gateProduct ℓ 0 (X₀ t) w ≠ 0) :
    ∀ s ∈ Icc 0 L, (∀ i, X₀ s i ∈ interior R.pts) →
    ∀ a b c, X₀ t = Clock.sites A m₀ I a → X₀ s = Clock.sites A m₀ I b →
       |c| ≤ 2 * A.d → c ≤ 0 → Wrap L t s c → b-a = c := by
  intro s ht' hi' a b c at_t at_s hc hn' hw
  obtain ⟨V,hv,hV⟩ := hX t ht hi
  have ho (j) : ¬Y.nearTip ℓ (w j) ∧ X₀ t j ∈ interior R.pts ∧
      (Y.A.m (w j)).f (X₀ t j) ≠ 0 := by
    have hh : F.outside ℓ 0 (w j) (X₀ t j) ≠ 0 := fun h =>
      hF (Finset.prod_eq_zero (Finset.mem_univ j) h)
    refine ⟨fun h => hh (if_pos h),hi j,?_⟩
    have he : (F.G.m 0 (w j)).f (X₀ t j) ≠ 0 := fun h => hh (by simp [Mobile.outside,h])
    exact F.G.support.self_of_nhds (w j) (subset_tsupport _ he)

  obtain ⟨l',I',a',ha',he,hq⟩ := direction_at hs hr hf hm hz hη hε ho hv
  let W := walls hf hm.1
  obtain ⟨J,_,hJ⟩ := Clock.same W F I (Clock.transitive W I I' hm)
  have h₀ : |c| ≤ P.t := by linarith [(sheet_of A hd.1).1,P.pos]
  obtain ⟨i,hi₀⟩ := I'.corner
  have hi₁ := (W.clear i (Finset.mem_compl.mp hi₀)).2
  have chart := hm.2.self_of_nhds i
  rw [regular_zero hn hR,hi₁] at chart
  have hu : ‖I'.G.entering i‖ = 1 :=
    Angular.unit_norm (sub_ne_zero.mpr (I'.located.ne_before i))
  have hx : dist (X₀ t i) (A.center i) ≤ A.d := by
    rw [he,arriveAt,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]
    exact ha'
  have hxy : X₀ s i = X₀ t i + c • I'.G.entering i := by
    have h₁ := hV s ht' hi' c h₀ hw i
    rcases hn'.eq_or_lt with h|h
    · rw [h,zero_smul,add_zero,h₁.2.2 h]
    obtain ⟨_,h₂⟩ := h₁.2.1 h
    have hp := (Y.positive.trans A.short.1).trans A.margin
    simpa only [foldSite,neg_smul,sub_neg_eq_add,hq] using
      retreat hn hR chart hp hx (hi' i) h₂ (by linarith [(abs_le.mp hc).1])
  have H (u : ℝ) : Clock.sites A m₀ I u i = A.center i + u • I'.G.entering i := by
    rw [←hJ,Clock.sites,hi₁,foldSite]
    rfl
  rw [at_s,at_t,H,H,add_assoc,← add_smul,add_right_inj] at hxy
  exact sub_eq_iff_eq_add'.mpr (smul_left_injective ℝ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) hxy)

end Stage
end Polygon.Transfer.NormalForm.Sectors

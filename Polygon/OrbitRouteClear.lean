import Polygon.OrbitRouteExcess

/-! # Uniform separation of the two physical sheets at a strict tip

A compact set of rays and a time margin are chosen before the slab.
The geometrical part is then rapidly decreasing for *any* slab in
this margin, including a time cutoff whose plateau misses the front. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff
variable {T d : ℝ} {U : Set Rays} {X : Rays} {W : Slab}

structure StrictBand (T d : ℝ) (U : Set Rays) : Prop where
  compact : IsCompact U
  valid : ∀ z ∈ U, Legal z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2
  smooth : ∃ F : Angle × ℝ → ℝ, ∀ z ∈ U, ∀ q : ℝ, 0 ≤ q →
    ContDiffAt ℝ ∞ F (z.1,q) ∧ F (z.1,q) = kernel z.1 q
  images : ∃ S : Finset ℤ, ∀ z ∈ U, ∀ j, visible z j →
    j ∈ S ∧ distanceAt z j ≤ T-d

theorem strict_band (hl : Legal X.1) (hr : 0 < X.2.1) (hs : 0 < X.2.2)
    (he : X.2.1 + X.2.2 = T) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ U ∈ 𝓝 X, StrictBand T d U := by
  obtain ⟨S,L,_,hL,h⟩ := stable_gap (w:=X.1.1) (ψ:=X.1.2) hl hr hs
  obtain ⟨F,hF⟩ := hl.full
  have h₁ : Tendsto Prod.fst (𝓝 X) (𝓝 X.1) := continuous_fst.tendsto _
  have h₂ : Continuous (fun z : Rays => z.2.1) := by fun_prop
  have h₃ : Continuous (fun z : Rays => z.2.2) := by fun_prop
  obtain ⟨r,hR,hv⟩ := nhds_basis_closedBall.mem_iff.mp
    (h.and ((h₁.eventually (hl.near.and hF)).and
      (((h₂.tendsto X).eventually (eventually_gt_nhds hr)).and
        ((h₃.tendsto X).eventually (eventually_gt_nhds hs)))))
  filter_upwards [eventually_lt_nhds (sub_pos.mpr (hL.trans_eq he))] with d hd
  refine ⟨closedBall X r,closedBall_mem_nhds _ hR,isCompact_closedBall _ _,?_,?_,?_⟩
  · exact fun z hz => ⟨(hv hz).2.1.1,(hv hz).2.2⟩
  · exact ⟨F,fun z hz => (hv hz).2.1.2⟩
  exact ⟨S,fun z hz j hj => ⟨((hv hz).1.2 j hj).1,
    ((hv hz).1.2 j hj).2.trans (by linarith)⟩⟩

def delay (W : Slab) (z : Rays) (h p t : ℝ) :=
  W.lag z.1.1 z.1.2 z.2.1 z.2.2 h p t

theorem StrictBand.rapid (H : StrictBand T d U) (hw : T-d < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
      |p/h|^j * ‖W.lagged z h p t - W.delay z h p t‖ ≤ C := by
  obtain ⟨S,hS⟩ := H.images
  obtain ⟨C,hC,h⟩ := reflected_rapid S hw j
  refine ⟨C,hC,fun z hz v p t => ?_⟩
  obtain ⟨hl,hr,hs⟩ := H.valid z hz
  have he : W.lagged z v p t = W.reflected z v p t + W.delay z v p t :=
    (W.test v p t).action_retarded hl.positive hr hs _
  rw [he,add_sub_cancel_right]
  exact h z ⟨hw,hl.positive,hS z hz⟩ v p t

def delayPair (W : Slab) (x : Bool → Rays) (h p t : ℝ) :=
  W.delay (x false) h p t - W.delay (x true) h p t

theorem strict_pair {V : Bool → Set Rays}
    (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioo (0:ℝ) π, ∀ x ∈ Sector.cone δ, ∀ y ∈ Sector.cone δ,
      (∀ b, physicalRays δ x y b ∈ V b) → ∀ h p t : ℝ,
      |p/h|^j * ‖(W.test h p t).weakKernel δ x y -
        W.delayPair (physicalRays δ x y) h p t‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := (H false).rapid hw j
  obtain ⟨B,hB,hb⟩ := (H true).rapid hw j
  refine ⟨A+B,by positivity,fun δ hd x hx y hy hv u p t => ?_⟩
  rw [Sector.Test.weak_pair_split _ hd hx hy,delayPair,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (ha _ (hv false) u p t) (hb _ (hv true) u p t)

end Polygon.Transfer.NormalForm.Cone.Slab

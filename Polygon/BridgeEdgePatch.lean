import Polygon.BridgeEdgeTarget
import Polygon.BridgeEdgePartial
import Polygon.BridgeEdgeTest

/-! # Smooth test functions and the matching trace on the graph of the inner body -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Set Filter Topology Metric Real Clusters OrbitMark
open scoped ContDiff RealInnerProductSpace
attribute [local instance] Capacity.Dirichlet.separable

variable {n : ℕ} {R A : Body} {K P : ℕ → Body} {a b d L r : ℝ} {χ : ℝ → ℝ}

lemma ball_interval {x : ℝ} (h : x ∈ ball edge r) : x ∈ Ioo (edge-r) (edge+r) := by
  rw [mem_ball,Real.dist_eq,abs_lt] at h
  constructor <;> linarith [h.1,h.2]

lemma Panel.weaken {f U : Plane → ℝ} {c v : Plane}
    (H : Panel f U c v (edge-r) (edge+r) d L) {L' : ℝ} (hl : L ≤ L') :
    Panel f U c v (edge-r) (edge+r) d L' :=
  ⟨H.smooth,H.unit,H.value,H.zero,H.nearby,
    fun _ hx _ hy => (H.first _ hx _ hy).trans hl,fun _ hw _ _ =>
    (H.second _ hw _ _).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)⟩

variable [CompactSpace A.pts] {F : Frames n R K} {i : Fin n}

set_option maxHeartbeats 1100000 in
lemma patch (S : Family A R P K) (hA : ∀ k, (S.outer k).pts ⊆ A.pts)
    (G U : ℕ → Plane → ℝ) (hr : 0 < r) (hre : r < edge)
    (hd : 0 < d) (hi : Icc a b ⊆ ball edge r) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo a b)
    (B : ContDiffBump (0:ℝ)) (hB : B.rOut < d)
    (hp : ∀ᶠ k in atTop, Panel (G k) (U k) (F.c i k) (F.v i k) (edge-r) (edge+r) d L)
    (ho : ∀ᶠ k in atTop, ∀ p ∈ (S.outer k).pts,
      ⟪F.v i k,p⟫ ≤ ⟪F.v i k,F.c i k⟫)
    (hg : ∀ᶠ k in atTop, ∀ x ∈ Icc a b, ∀ y ∈ Ioc (height (F.bodies i k) x) B.rOut,
        frame (F.c i k) (F.v i k) (x,y) ∈ interior (aligned (K k) R).pts) :
    ClassicalPatch S G (fun k => testMap A hc B (F.c i k,F.v i k))
      (fun k => height (F.bodies i k)) (F.c i) (F.v i) a b B.rIn := by
  obtain ⟨D,hD⟩ := mask_bounded hc B A (F.center i) (F.normal i)
  let L' := max (max d L) D
  have hL : L ≤ L' := (le_max_right d L).trans (le_max_left ..)
  have hd' : d ≤ L' := (le_max_left d L).trans (le_max_left ..)
  have hD' : D ≤ L' := le_max_right ..
  refine ⟨r,d,L',hr,hre,hd,hd',?_⟩
  filter_upwards [hD,hp,ho,hg,F.support i,(F.sections i).across ha hab hb B.rIn_pos] with
    k hk hp' ho' hg' hf hh
  let c := F.c i k
  let v := F.v i k
  let I := aligned (K k) R
  have hv : ‖v‖ = 1 := hf.2.1
  have hsub : I.pts ⊆ A.pts := (S.enclosing k).trans (hA k)
  have hmem {p : Plane} (ht : p ∈ tsupport (mask χ B c v)) :
      axialCoord c v p ∈ ball edge r ∧ |depth c v p| ≤ B.rOut :=
    ⟨hi (Ioo_subset_Icc_self (mask_support hs ht).1),(mask_support hs ht).2⟩
  refine ⟨pull (U k) c v,mask χ B c v,(hp'.weaken hL).reflected (hd.le.trans hd')
    (fun _ hx => Ioo_subset_Icc_self (ball_interval hx)),mask_smooth hc hs hv c B,?_,?_,?_,?_,?_⟩
  · intro p h
    simp only [test_apply hc B _ _ _ h];rfl
  · intro p h
    exact ⟨(hk p (hsub h)).1.trans hD',(hk p (hsub h)).2.trans hD'⟩
  · intro p h h' h''
    rw [test_apply hc B _ _ _ (hA k (interior_subset h))]
    by_contra hu
    obtain ⟨hx,hy⟩ := test_support hs hu
    have hx' := Ioo_subset_Icc_self hx
    have h₁ : 0 < depth c v p := sub_pos.mpr (Strict.Helm.support_strict hv ho' h)
    have h₂ : depth c v p ≤ B.rIn := by
      by_contra! hl
      have H := hg' _ hx' (depth c v p)
        ⟨(hh _ hx').2.2.trans hl,((le_abs_self _).trans_lt hy).le⟩
      change frame c v (coords c v p) ∈ interior I.pts at H
      rw [frame_inverse hv] at H
      exact h' (interior_subset H)
    exact h'' ⟨⟨coords c v p,⟨Ioo_subset_Ioc_self hx,h₁,h₂⟩,frame_inverse hv c p⟩,h'⟩
  · intro y hy hy'
    have hcy := inverse_frame hv c y
    have hx : axialCoord c v (frame c v y) = y.1 := congrArg Prod.fst hcy
    have hz : depth c v (frame c v y) = y.2 := congrArg Prod.snd hcy
    obtain ⟨h₁,h₂⟩ := hmem hy'
    rw [hx] at h₁
    rw [hz] at h₂
    exact ⟨ball_interval h₁,hz ▸ sub_pos.mpr (Strict.Helm.support_strict hv hf.2.2 hy),
      (le_abs_self _).trans_lt (h₂.trans_lt hB)⟩
  intro p h h'
  have ht : p ∈ tsupport (mask χ B c v) := subset_tsupport _ h'
  obtain ⟨hx,hy⟩ := hmem ht
  have hx' := Ioo_subset_Icc_self (mask_support hs ht).1
  have h₀ : 0 ≤ depth c v p := sub_nonneg.mpr (hf.2.2 p (I.compact.isClosed.frontier_subset h))
  have ht' : frame c v (coords c v p) ∈ I.pts := by
    rw [frame_inverse hv];exact I.compact.isClosed.frontier_subset h
  have he : height (F.bodies i k) (axialCoord c v p) = depth c v p := by
    have hn : ∀ y ∈ F.bodies i k, 0 ≤ y.2 := fun _ h => frame_inward hv (hf.2.2 _ h)
    have hcl : IsClosed (F.bodies i k) := I.compact.isClosed.preimage (frame_cont c v)
    refine le_antisymm (min_height hcl hn (x:=axialCoord c v p) (y:=depth c v p) ht').2.2
      (not_lt.mp (fun hl => ?_))
    have H := hg' _ hx' (depth c v p) ⟨hl,(le_abs_self _).trans hy⟩
    change frame c v (coords c v p) ∈ interior I.pts at H
    rw [frame_inverse hv] at H
    exact h.2 H
  refine ⟨hx,?_⟩
  change G k p = U k (frame c v (axialCoord c v p,height (F.bodies i k) (axialCoord c v p)))
  rw [he]
  have hvv := hp'.value _ (Ioo_subset_Icc_self (ball_interval hx)) _
    ⟨h₀,(le_abs_self _).trans (hy.trans hB.le)⟩
  exact (congrArg (G k) (frame_inverse hv c p).symm).trans hvv.symm

end SideKernel.Edge
end Polygon

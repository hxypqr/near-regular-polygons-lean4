import Polygon.OrbitRouteMovingMesh
import Polygon.OrbitHexWindowExactWordMass

/-! # Moving masks with the original corner labels

The mask may move while the decision to erase a label remains fixed.
On the reference polygon the moving masks still sum to one. Signed
erasure restores the pointwise partition on every clear sampled cycle. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L r : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {z : space n} {S : Window.Schedule (P.n+1)} {E : Finset (Fin (P.n+1))}

namespace Mobile
variable (B : Mobile Y Z)

theorem ready_ray (x : space n) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    B.Ready (h • s • x) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp B.ready
  have ht : Tendsto (fun h : ℝ => h * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := hi.mul_const ‖x‖
    rw [zero_mul] at he
    exact he
  filter_upwards [ht.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin]
    with h hh (hp : 0 < h) s hs
  apply hd
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_smul,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hs.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs.2) hp.le).trans_lt hh

theorem reference_sum (hz : B.Ready z) {p : Plane} (hp : p ∈ R.pts) :
    ∑ j, ((B.G.m z j).f p).re = 1 := by
  have he : EqOn (fun y => ∑ j, ((B.G.m z j).f y).re) (fun _ => (1:ℝ)) (interior R.pts) := by
    intro y hy
    rw [← Shear.regular_zero hn hR] at hy
    have hu : ∑ j, (B.G.m z j).f y = 1 := hz.fine.valid.self_of_nhds.2.1 y hy
    simpa only [Complex.re_sum,Complex.one_re] using congrArg Complex.re hu
  apply he.closure (continuous_finsetSum _ fun j _ =>
    Complex.continuous_re.comp (B.G.smooth_mask z j).continuous) continuous_const
  rw [R.convex.closure_interior_eq_closure_of_nonempty_interior R.inside]
  exact subset_closure hp

def outside (r : ℝ) (z : space n) (j : Fin Y.A.count) (p : Plane) :=
  if Y.nearTip r j then 0 else ((B.G.m z j).f p).re

def far (r : ℝ) (z : space n) (p : Plane) := ∑ j, B.outside r z j p

theorem plateau (hz : B.Ready z) {p : Plane} (hp : p ∈ R.pts) (ha : InteriorCut n r p) :
    B.far r z p = 1 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (B.reference_sum hz hp)
  intro j _
  by_cases hj : Y.nearTip r j
  · have he : (B.G.m z j).f p = 0 := by
      by_contra h
      exact hj p (hz.support j (subset_tsupport _ h)) ha
    simp only [outside,if_pos hj,he,Complex.zero_re]
  exact if_neg hj

variable {I : Type} [Fintype I]

def gateProduct (r : ℝ) (z : space n) (X : I → Plane) (w : I → Fin Y.A.count) :=
  ∏ i, B.outside r z (w i) (X i)

theorem gateProduct_smooth (r : ℝ) (w : I → Fin Y.A.count) :
    ContDiff ℝ ∞ (fun a : space n × (I → Plane) => B.gateProduct r a.1 a.2 w) := by
  have hh (s : Finset I) : ContDiff ℝ ∞ (fun a : space n × (I → Plane) =>
      ∏ i ∈ s, B.outside r a.1 (w i) (a.2 i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      refine ContDiff.mul ?_ ih
      by_cases hj : Y.nearTip r (w i)
      · simp only [outside,if_pos hj]; exact contDiff_const
      simp only [outside,if_neg hj]
      exact Complex.reCLM.contDiff.comp ((B.G.smooth (w i)).comp
        (contDiff_fst.prodMk ((contDiff_apply ℝ Plane i).comp contDiff_snd)))
  exact hh _

theorem gateProduct_range (r : ℝ) (z : space n) (X : I → Plane) (w : I → Fin Y.A.count) :
    B.gateProduct r z X w ∈ Icc (0:ℝ) 1 := by
  have hv (i : I) : B.outside r z (w i) (X i) ∈ Icc (0:ℝ) 1 := by
    unfold outside
    split
    · exact ⟨le_rfl,zero_le_one⟩
    obtain ⟨t,ht,he⟩ := B.G.values z (w i) (X i)
    simpa only [he,Complex.ofReal_re] using ht
  exact ⟨Finset.prod_nonneg fun i _ => (hv i).1,
    Finset.prod_le_one (fun i _ => (hv i).1) fun i _ => (hv i).2⟩

theorem gateProduct_factor (r : ℝ) (z : space n) (X : Fin (S.degree+1) → Plane)
    (w : Y.SlotWord S) :
    (B.gateProduct r z X w : ℂ) =
      Y.slotWeight r (S:=S) w * ∏ i, (B.G.m z (w i)).f (X i) := by
  rw [gateProduct,Complex.ofReal_prod,Mesh.slotWeight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨t,_,he⟩ := B.G.values z (w i) (X i)
  by_cases hj : Y.nearTip r (w i) <;> simp [outside,hj,Mesh.farMask,he]

theorem word_sum (r : ℝ) (z : space n) (H : Synced E S) (X : Fin (P.n+1) → Plane) :
    ∑ w : Y.SlotWord S, B.gateProduct r z (fun i => X (H.sites i).val) w =
      ∏ i ∈ Finset.univ \ E, B.far r z (X i) := by
  let g := fun i : Fin (S.degree+1) => fun j => B.outside r z j (X (H.sites i).val)
  have hs := Fintype.prod_sum (κ := fun _ : Fin (S.degree+1) => Fin Y.A.count) g
  unfold gateProduct
  rw [←hs,Finset.prod_subtype (p := fun i => i ∈ Finset.univ \ E) _ (fun i => Iff.rfl)]
  exact Fintype.prod_equiv H.sites _ _ (fun _ => rfl)

theorem gateProduct_support (hz : B.Ready z) (hε : 4 * Y.ε ≤ r)
    {X : I → Plane} {w : I → Fin Y.A.count} (he : B.gateProduct r z X w ≠ 0) (i : I) :
    ¬Y.nearTip r (w i) ∧ X i ∈ Y.A.supports (w i) ∧ InteriorCut n (r/2) (X i) := by
  have hi : B.outside r z (w i) (X i) ≠ 0 := fun h => he (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hn' : ¬Y.nearTip r (w i) := fun h => hi (if_pos h)
  have hx : X i ∈ Y.A.supports (w i) := by
    apply hz.support
    apply subset_tsupport
    intro h
    have h' : (B.G.m z (w i)).f (X i) = 0 := h
    exact hi (by simp [outside,hn',h'])
  exact ⟨hn',hx,Y.far_support hε hn' hx⟩

private theorem signed_far {k : ℕ} (f : Fin (k+1) → ℝ)
    (hf : ∀ i, f (previous i) = 1 ∨ f i = 1) :
    ∑ S ∈ isolatedSets k, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∏ i ∈ Finset.univ \ E, f i = 1 := by
  let a (S : Finset (Fin (k+1))) := (∏ i ∈ S, (1-f i)) * ∏ i ∈ Finset.univ \ S, f i
  have ha (S : Finset (Fin (k+1))) : a S = ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∏ i ∈ Finset.univ \ E, f i := by
    unfold a
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add,Finset.sum_mul]
    refine Finset.sum_congr rfl fun E he => ?_
    have hn := Finset.mem_powerset.mp he
    have h : Finset.univ \ E = (S \ E) ∪ (Finset.univ \ S) := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
      have : i ∈ E → i ∈ S := fun h => hn h
      tauto
    have hd : Disjoint (S \ E) (Finset.univ \ S) :=
      Finset.disjoint_left.mpr fun _ hi hj =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
    rw [h,Finset.prod_union hd,Finset.prod_const_one,one_mul,
      show (∏ i ∈ S \ E, -f i) = ∏ i ∈ S \ E, (-1:ℝ) * f i by simp,
      Finset.prod_mul_distrib,Finset.prod_const,mul_assoc]
  simp_rw [← ha]
  unfold isolatedSets
  rw [Finset.sum_filter]
  calc
    _ = ∑ S ∈ Finset.univ.powerset, a S := by
      apply Finset.sum_congr rfl
      intro S _
      split
      · rfl
      next hs =>
        unfold Isolated at hs
        push Not at hs
        obtain ⟨i,hi,hp⟩ := hs
        obtain ⟨j,hj,he⟩ : ∃ j ∈ S, f j = 1 :=
          (hf i).elim (fun h => ⟨_,hp,h⟩) fun h => ⟨_,hi,h⟩
        unfold a
        rw [Finset.prod_eq_zero hj (show 1-f j = 0 by rw [he,sub_self]),zero_mul]
    _ = 1 := by
      unfold a
      rw [← Finset.prod_add]
      simp

theorem signed_partition (hz : B.Ready z) {X : Fin (P.n+1) → Plane}
    (hx : ∀ i, X i ∈ R.pts) (hc : Clear n r X) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℝ)^(S \ E).card *
      ∏ i ∈ Finset.univ \ E, B.far r z (X i) = 1 :=
  signed_far (fun i => B.far r z (X i)) fun i =>
    (hc i).imp (B.plateau hz (hx _)) (B.plateau hz (hx _))

end Mobile
end Polygon.Transfer.NormalForm.Sectors
